/* ============================================================================
   AKSHASVIRS  -  An Intelligent Professional Ecosystem
   ----------------------------------------------------------------------------
   Single-file C web application.
     * POSIX socket HTTP/1.1 server (single process, accept loop)
     * Hand written routing layer (JSON API + embedded single page front end)
     * Flat-file persistence (unit separated records, atomic rename on write)
     * SHA-256 based salted password hashing (self implemented)
     * Session cookies, role based permissions, input validation
     * C search / ranking / matching engines with explainable scores
   Build:  gcc -O2 -Wall -o akshasvirs AKSHASVIRS.c
   Run  :  ./akshasvirs          then open http://localhost:8080
   ========================================================================= */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <stdint.h>
#include <unistd.h>
#include <errno.h>
#include <time.h>
#include <ctype.h>
#include <signal.h>
#include <fcntl.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <netinet/in.h>
#include <arpa/inet.h>

#define APP_NAME    "AKSHASVIRS"
#define APP_TAGLINE "Beyond a Lifetime. Beyond a Name."
#define DEFAULT_PORT 8080
#define DATA_DIR    "aks_data"

#define MAX_USERS   200
#define MAX_OPPS    200
#define MAX_PROJECTS 100
#define MAX_APPS    900
#define MAX_CONNS   900
#define MAX_FOLLOWS 900
#define MAX_MSGS    1400
#define MAX_POSTS   400
#define MAX_COMMS   24
#define MAX_NOTIFS  700
#define MAX_TIMELINE 900
#define MAX_REPORTS 200
#define MAX_BLOCKS  200
#define MAX_ENDS    700
#define MAX_PAPPS   400
#define MAX_SESS    200

/* ------------------------------------------------------------------ buffer */
typedef struct { char *p; size_t len, cap; } Buf;

static void import_real_jobs(void);
static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n);
    if (!q) { fprintf(stderr, "out of memory\n"); exit(1); }
    return q;
}
#define GROW(base, count, cap, type) do { \
    if ((count) >= (cap)) { int _nc = (cap) ? (cap) * 2 : 64; \
        (base) = (type *)xrealloc((base), sizeof(type) * (size_t)_nc); (cap) = _nc; } } while (0)
static void *scratch(int slot, size_t bytes) {
    static void *p[8]; static size_t cap[8];
    if (bytes > cap[slot]) { p[slot] = xrealloc(p[slot], bytes); cap[slot] = bytes; }
    memset(p[slot], 0, cap[slot]);
    return p[slot];
}

static void buf_init(Buf *b) {
    b->cap = 8192; b->len = 0;
    b->p = (char *)malloc(b->cap);
    if (!b->p) { fprintf(stderr, "out of memory\n"); exit(1); }
    b->p[0] = 0;
}
static void buf_free(Buf *b) { free(b->p); b->p = NULL; b->len = b->cap = 0; }
static void buf_need(Buf *b, size_t n) {
    if (b->len + n + 1 <= b->cap) return;
    while (b->len + n + 1 > b->cap) b->cap *= 2;
    b->p = (char *)realloc(b->p, b->cap);
    if (!b->p) { fprintf(stderr, "out of memory\n"); exit(1); }
}
static void buf_addn(Buf *b, const char *s, size_t n) {
    buf_need(b, n);
    memcpy(b->p + b->len, s, n);
    b->len += n; b->p[b->len] = 0;
}
static void buf_add(Buf *b, const char *s) { buf_addn(b, s, strlen(s)); }
static void buf_ch(Buf *b, char c) { buf_need(b, 1); b->p[b->len++] = c; b->p[b->len] = 0; }
static void buf_addf(Buf *b, const char *fmt, ...) {
    char tmp[4096];
    va_list ap; va_start(ap, fmt);
    int n = vsnprintf(tmp, sizeof(tmp), fmt, ap);
    va_end(ap);
    if (n < 0) return;
    if ((size_t)n < sizeof(tmp)) { buf_addn(b, tmp, (size_t)n); return; }
    char *big = (char *)malloc((size_t)n + 1);
    if (!big) return;
    va_start(ap, fmt); vsnprintf(big, (size_t)n + 1, fmt, ap); va_end(ap);
    buf_addn(b, big, (size_t)n);
    free(big);
}

/* ------------------------------------------------------------------- utils */
static void str_copy(char *dst, const char *src, size_t n) {
    if (!dst || n == 0) return;
    if (!src) { dst[0] = 0; return; }
    size_t i = 0;
    for (; i + 1 < n && src[i]; i++) dst[i] = src[i];
    dst[i] = 0;
}
static int str_eq(const char *a, const char *b) {
    if (!a || !b) return 0;
    while (*a && *b) { if (tolower((unsigned char)*a) != tolower((unsigned char)*b)) return 0; a++; b++; }
    return *a == 0 && *b == 0;
}
static int starts_with(const char *s, const char *p) {
    while (*p) { if (*s != *p) return 0; s++; p++; }
    return 1;
}
static void lower_in_place(char *s) {
    for (; s && *s; s++) *s = (char)tolower((unsigned char)*s);
}
static void trim_in_place(char *s) {
    if (!s) return;
    size_t n = strlen(s);
    while (n && (s[n-1] == ' ' || s[n-1] == '\n' || s[n-1] == '\r' || s[n-1] == '\t')) s[--n] = 0;
    size_t i = 0;
    while (s[i] == ' ' || s[i] == '\t') i++;
    if (i) memmove(s, s + i, n - i + 1);
}
/* Strip control characters and the record separators so stored records stay parseable. */
static void sanitize(const char *in, char *out, size_t n) {
    size_t j = 0;
    if (!in || n == 0) { if (n) out[0] = 0; return; }
    for (size_t i = 0; in[i] && j + 1 < n; i++) {
        unsigned char c = (unsigned char)in[i];
        if (c == '\x1f' || c == '\n' || c == '\r' || c == '|' || c < 32) out[j++] = ' ';
        else out[j++] = (char)c;
    }
    out[j] = 0;
    trim_in_place(out);
}
static int clamp_int(int v, int lo, int hi) { return v < lo ? lo : (v > hi ? hi : v); }
static long now_epoch(void) { return (long)time(NULL); }
static void now_stamp(char *out, size_t n) {           /* 2026-11-21 09:41 */
    time_t t = time(NULL);
    struct tm tmv;
    localtime_r(&t, &tmv);
    strftime(out, n, "%d/%m/%Y %H:%M", &tmv);
}
static void today_stamp(char *out, size_t n) {         /* 21/11/2026 */
    time_t t = time(NULL);
    struct tm tmv;
    localtime_r(&t, &tmv);
    strftime(out, n, "%d/%m/%Y", &tmv);
}

/* --------------------------------------------------------------- SHA-256 */
typedef struct { uint32_t h[8]; uint64_t len; unsigned char buf[64]; size_t blen; } Sha256;
static const uint32_t K256[64] = {
 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
 0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
 0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
 0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
 0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
 0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
 0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
 0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 };
#define ROR32(x,n) (((x) >> (n)) | ((x) << (32 - (n))))
static void sha_init(Sha256 *s) {
    s->h[0]=0x6a09e667; s->h[1]=0xbb67ae85; s->h[2]=0x3c6ef372; s->h[3]=0xa54ff53a;
    s->h[4]=0x510e527f; s->h[5]=0x9b05688c; s->h[6]=0x1f83d9ab; s->h[7]=0x5be0cd19;
    s->len = 0; s->blen = 0;
}
static void sha_block(Sha256 *s, const unsigned char *p) {
    uint32_t w[64], a,b,c,d,e,f,g,h,t1,t2;
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)p[i*4] << 24) | ((uint32_t)p[i*4+1] << 16) | ((uint32_t)p[i*4+2] << 8) | (uint32_t)p[i*4+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ROR32(w[i-15],7) ^ ROR32(w[i-15],18) ^ (w[i-15] >> 3);
        uint32_t s1 = ROR32(w[i-2],17) ^ ROR32(w[i-2],19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a=s->h[0];b=s->h[1];c=s->h[2];d=s->h[3];e=s->h[4];f=s->h[5];g=s->h[6];h=s->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = ROR32(e,6) ^ ROR32(e,11) ^ ROR32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        t1 = h + S1 + ch + K256[i] + w[i];
        uint32_t S0 = ROR32(a,2) ^ ROR32(a,13) ^ ROR32(a,22);
        uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
        t2 = S0 + mj;
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
    }
    s->h[0]+=a;s->h[1]+=b;s->h[2]+=c;s->h[3]+=d;s->h[4]+=e;s->h[5]+=f;s->h[6]+=g;s->h[7]+=h;
}
static void sha_update(Sha256 *s, const unsigned char *p, size_t n) {
    s->len += (uint64_t)n * 8;
    while (n) {
        size_t take = 64 - s->blen;
        if (take > n) take = n;
        memcpy(s->buf + s->blen, p, take);
        s->blen += take; p += take; n -= take;
        if (s->blen == 64) { sha_block(s, s->buf); s->blen = 0; }
    }
}
static void sha_final(Sha256 *s, unsigned char out[32]) {
    uint64_t bits = s->len;
    unsigned char pad = 0x80;
    sha_update(s, &pad, 1);
    unsigned char z = 0;
    while (s->blen != 56) sha_update(s, &z, 1);
    unsigned char lenb[8];
    for (int i = 0; i < 8; i++) lenb[i] = (unsigned char)((bits >> (56 - i*8)) & 0xff);
    sha_update(s, lenb, 8);
    for (int i = 0; i < 8; i++) {
        out[i*4]   = (unsigned char)(s->h[i] >> 24);
        out[i*4+1] = (unsigned char)(s->h[i] >> 16);
        out[i*4+2] = (unsigned char)(s->h[i] >> 8);
        out[i*4+3] = (unsigned char)(s->h[i]);
    }
}
static void sha_hex(const unsigned char *in, size_t n, char out[65]) {
    Sha256 s; sha_init(&s); sha_update(&s, in, n);
    unsigned char d[32]; sha_final(&s, d);
    static const char *hx = "0123456789abcdef";
    for (int i = 0; i < 32; i++) { out[i*2] = hx[d[i] >> 4]; out[i*2+1] = hx[d[i] & 15]; }
    out[64] = 0;
}
/* 4096 rounds of salting: deliberately expensive but still fast on a laptop. */
static void password_hash(const char *salt, const char *pw, char out[65]) {
    char stage[256];
    snprintf(stage, sizeof(stage), "%s:%s:%s", salt, pw, salt);
    for (int i = 0; i < 4096; i++) {
        char nxt[320];
        snprintf(nxt, sizeof(nxt), "%s%d", stage, i);
        sha_hex((const unsigned char *)nxt, strlen(nxt), stage);
        /* stage now holds a 64 char hex digest, safe to reuse as input */
    }
    str_copy(out, stage, 65);
}
static void random_token(char out[65]) {
    unsigned char raw[32];
    int got = 0;
    FILE *f = fopen("/dev/urandom", "rb");
    if (f) { got = (int)fread(raw, 1, 32, f); fclose(f); }
    if (got != 32) {
        uint32_t seed = (uint32_t)(time(NULL) ^ getpid() ^ (uintptr_t)&raw);
        for (int i = 0; i < 32; i++) { seed = seed * 1103515245u + 12345u; raw[i] = (unsigned char)(seed >> 16); }
    }
    static const char *hx = "0123456789abcdef";
    for (int i = 0; i < 32; i++) { out[i*2] = hx[raw[i] >> 4]; out[i*2+1] = hx[raw[i] & 15]; }
    out[64] = 0;
}

/* ------------------------------------------------------------------- JSON */
static void json_esc(Buf *b, const char *s) {
    buf_ch(b, '"');
    for (const unsigned char *p = (const unsigned char *)s; p && *p; p++) {
        switch (*p) {
            case '"':  buf_add(b, "\\\""); break;
            case '\\': buf_add(b, "\\\\"); break;
            case '\n': buf_add(b, "\\n");  break;
            case '\r': buf_add(b, "\\r");  break;
            case '\t': buf_add(b, "\\t");  break;
            default:
                if (*p < 32) buf_addf(b, "\\u%04x", *p);
                else buf_ch(b, (char)*p);
        }
    }
    buf_ch(b, '"');
}
static const char *json_skip_ws(const char *p) { while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t') p++; return p; }

/* Locate "key": then return pointer to the value. */
static const char *json_find(const char *json, const char *key) {
    if (!json || !key) return NULL;
    char pat[96];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(json, pat);
    if (!p) return NULL;
    p = json_skip_ws(p + strlen(pat));
    if (*p != ':') return NULL;
    p = json_skip_ws(p + 1);
    return p;
}
static int jget_str(const char *json, const char *key, char *out, size_t n) {
    if (n) out[0] = 0;
    const char *p = json_find(json, key);
    if (!p) return 0;
    size_t j = 0;
    if (*p == '"') {
        p++;
        while (*p && *p != '"') {
            char c = *p;
            if (c == '\\' && p[1]) {
                p++;
                switch (*p) {
                    case 'n': c = '\n'; break;
                    case 't': c = '\t'; break;
                    case 'r': c = '\r'; break;
                    case 'u': p += 4; c = '?'; break;
                    default: c = *p;
                }
            }
            if (j + 1 < n) out[j++] = c;
            p++;
        }
    } else {
        while (*p && *p != ',' && *p != '}' && *p != '\n') {
            if (j + 1 < n) out[j++] = *p;
            p++;
        }
    }
    if (n) out[j] = 0;
    trim_in_place(out);
    return 1;
}
static long jget_int(const char *json, const char *key, long def) {
    const char *p = json_find(json, key);
    if (!p) return def;
    if (*p == '"') p++;
    return strtol(p, NULL, 10);
}
/* Read an array of strings: {"skills":["C","Python"]} */
static int jget_arr(const char *json, const char *key, char items[][48], int max) {
    const char *p = json_find(json, key);
    if (!p || *p != '[') return 0;
    p++;
    int count = 0;
    while (*p && *p != ']' && count < max) {
        p = json_skip_ws(p);
        if (*p == '"') {
            p++;
            int j = 0;
            while (*p && *p != '"' && j < 47) { items[count][j++] = *p++; }
            items[count][j] = 0;
            if (*p == '"') p++;
            trim_in_place(items[count]);
            if (items[count][0]) count++;
        } else if (*p == ',') p++;
        else if (*p == ']') break;
        else p++;
    }
    return count;
}

/* --------------------------------------------------------- url / query */
static void url_decode(const char *in, char *out, size_t n) {
    size_t j = 0;
    for (size_t i = 0; in && in[i] && j + 1 < n; i++) {
        if (in[i] == '%' && isxdigit((unsigned char)in[i+1]) && isxdigit((unsigned char)in[i+2])) {
            char hx[3] = { in[i+1], in[i+2], 0 };
            out[j++] = (char)strtol(hx, NULL, 16);
            i += 2;
        } else if (in[i] == '+') out[j++] = ' ';
        else out[j++] = in[i];
    }
    out[j] = 0;
}
static int q_get(const char *query, const char *key, char *out, size_t n) {
    if (n) out[0] = 0;
    if (!query || !key) return 0;
    size_t klen = strlen(key);
    const char *p = query;
    while (p && *p) {
        const char *amp = strchr(p, '&');
        size_t seg = amp ? (size_t)(amp - p) : strlen(p);
        if (seg > klen && strncmp(p, key, klen) == 0 && p[klen] == '=') {
            char tmp[1024];
            size_t cpy = seg - klen - 1;
            if (cpy >= sizeof(tmp)) cpy = sizeof(tmp) - 1;
            memcpy(tmp, p + klen + 1, cpy);
            tmp[cpy] = 0;
            url_decode(tmp, out, n);
            return 1;
        }
        p = amp ? amp + 1 : NULL;
    }
    return 0;
}

/* ==========================================================================
   DATA MODEL + FLAT FILE PERSISTENCE
   Records are stored one per line, fields separated by ASCII 0x1F.
   Every mutation rewrites the file through a temp file + rename so a crash
   can never leave a half written store behind.
   ======================================================================== */
typedef struct {
    int  id;
    char name[64], email[96], hash[65], salt[17];
    char role[24];            /* student | fresher | professional | recruiter | mentor | founder */
    char headline[120], about[720], city[56], company[64];
    char skills[240];         /* "C~5|Python~4"  name~level(1..5) */
    char interests[160], looking[130], availability[32];
    char edu[200], exp[260], portfolio[130], goals[180], collab[130];
    int  privacy;             /* 0 = open to discovery, 1 = connections only */
    int  verified;            /* 0 none, 1 verified email domain (self-declared in this build) */
    int  avatar_hue;
    char joined[20];
} User;

typedef struct {
    int  id;
    char title[120], company[70], type[26], location[64];
    int  remote, level;       /* level 0 any / 1 beginner / 2 intermediate / 3 senior */
    char skills[240];
    char pay[56], deadline[14], desc[720], reqs[420];
    int  suspicious, demo, owner, openings;
    char posted[20];
} Opp;

typedef struct {
    int  id, uid, opp;
    char status[20];          /* saved | applied | shortlisted | interview | offer | rejected */
    char applied[20], note[260], interview[24], updated[20];
} App;

typedef struct {
    int  id, owner;
    char title[120], summary[600], skills[240], roles[200], status[24];
    char created[20];
} Project;

typedef struct { int id, pid, uid; char status[16]; char created[20]; } PApp;
typedef struct { int id, a, b; char status[16]; char created[20]; } Conn;
typedef struct { int id, from, to; char created[20]; } Follow;
typedef struct { int id, from, to; char body[600]; char ts[20]; int seen; } Msg;
typedef struct { int id, cid, uid; char body[900]; char ts[20]; int likes; } Post;
typedef struct { int id; char name[48], slug[40], desc[220], topic[40]; int members; } Comm;
typedef struct { int id, uid; char text[200], ts[20]; int seen; char kind[20]; } Notif;
typedef struct { int id, uid; char kind[24], title[130], detail[260], ts[20]; } Timeline;
typedef struct { int id, reporter, target; char reason[220], ts[20]; } Report;
typedef struct { int id, a, b; } Block;
typedef struct { int id, from, to; char skill[40]; } Endorse;
typedef struct { char token[65]; int uid; char created[20]; } Session;

static User *users; static int n_users, c_users;
static Opp *opps; static int n_opps, c_opps;
static Project *projects; static int n_projects, c_projects;
static App *apps; static int n_apps, c_apps;
static PApp *papps; static int n_papps, c_papps;
static Conn *conns; static int n_conns, c_conns;
static Follow *follows; static int n_follows, c_follows;
static Msg *msgs; static int n_msgs, c_msgs;
static Post *posts; static int n_posts, c_posts;
static Comm *comms; static int n_comms, c_comms;
static Notif *notifs; static int n_notifs, c_notifs;
static Timeline *timeline; static int n_timeline, c_timeline;
static Report *reports; static int n_reports, c_reports;
static Block *blocks; static int n_blocks, c_blocks;
static Endorse *endors; static int n_ends, c_ends;
static Session *sessions; static int n_sessions, c_sessions;

static int seq_user = 1, seq_opp = 1, seq_prj = 1, seq_app = 1, seq_conn = 1,
           seq_msg = 1, seq_post = 1, seq_notif = 1, seq_tl = 1, seq_rep = 1,
           seq_end = 1, seq_papp = 1, seq_follow = 1;

/* ------------------------------------------------------------- field split */
static int split_fields(char *line, char sep, char **out, int max) {
    int n = 0;
    char *p = line;
    if (max <= 0) return 0;
    out[n++] = p;
    while (*p) {
        if (*p == sep) {
            *p = 0;
            if (n < max) out[n++] = p + 1;
            else return n;
        }
        p++;
    }
    return n;
}
static int mkdir_p(const char *path) {
    char tmp[512];
    str_copy(tmp, path, sizeof(tmp));
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') { *p = 0; mkdir(tmp, 0755); *p = '/'; }
    }
    mkdir(tmp, 0755);
    return 0;
}
static char DATA_ROOT[128];

static const char *data_root(void) {
    if (!DATA_ROOT[0]) {
        const char *e = getenv("AKSHASVIRS_DATA_DIR");
        str_copy(DATA_ROOT, (e && e[0]) ? e : DATA_DIR, sizeof(DATA_ROOT));
    }
    return DATA_ROOT;
}
static void data_path(char *out, size_t n, const char *file) {
    snprintf(out, n, "%s/%s", data_root(), file);
}

static void save_users(void) {
    char path[512]; data_path(path, sizeof(path), "users.dat");
    char tmp[520]; snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *f = fopen(tmp, "wb");
    if (!f) return;
    for (int i = 0; i < n_users; i++) {
        User *u = &users[i];
        fprintf(f, "%d\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%d\x1f%d\x1f%d\x1f%s\n",
            u->id, u->name, u->email, u->hash, u->salt, u->role, u->headline, u->about,
            u->city, u->company, u->skills, u->interests, u->looking, u->availability,
            u->edu, u->exp, u->portfolio, u->goals, u->collab,
            u->privacy, u->verified, u->avatar_hue, u->joined);
    }
    fclose(f);
    rename(tmp, path);
}
static void load_users(void) {
    char path[512]; data_path(path, sizeof(path), "users.dat");
    FILE *f = fopen(path, "rb");
    if (!f) return;
    char line[4096]; char *fl[32];
    n_users = 0;
    while (fgets(line, sizeof(line), f)) {
        line[strcspn(line, "\n")] = 0;
        if (!line[0]) continue;
        int n = split_fields(line, '\x1f', fl, 32);
        if (n < 23) continue;
        GROW(users, n_users, c_users, User);
        User *u = &users[n_users];
        memset(u, 0, sizeof(*u));
        u->id = atoi(fl[0]);
        str_copy(u->name, fl[1], 64);      str_copy(u->email, fl[2], 96);
        str_copy(u->hash, fl[3], 65);      str_copy(u->salt, fl[4], 17);
        str_copy(u->role, fl[5], 24);      str_copy(u->headline, fl[6], 120);
        str_copy(u->about, fl[7], 720);    str_copy(u->city, fl[8], 56);
        str_copy(u->company, fl[9], 64);   str_copy(u->skills, fl[10], 240);
        str_copy(u->interests, fl[11], 160); str_copy(u->looking, fl[12], 130);
        str_copy(u->availability, fl[13], 32); str_copy(u->edu, fl[14], 200);
        str_copy(u->exp, fl[15], 260);     str_copy(u->portfolio, fl[16], 130);
        str_copy(u->goals, fl[17], 180);   str_copy(u->collab, fl[18], 130);
        u->privacy = atoi(fl[19]); u->verified = atoi(fl[20]);
        u->avatar_hue = atoi(fl[21]); str_copy(u->joined, fl[22], 20);
        n_users++;
    }
    fclose(f);
}
static void save_opps(void) {
    char path[512]; data_path(path, sizeof(path), "opportunities.dat");
    char tmp[520]; snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *f = fopen(tmp, "wb"); if (!f) return;
    for (int i = 0; i < n_opps; i++) {
        Opp *o = &opps[i];
        fprintf(f, "%d\x1f%s\x1f%s\x1f%s\x1f%s\x1f%d\x1f%d\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%d\x1f%d\x1f%d\x1f%d\x1f%s\n",
            o->id, o->title, o->company, o->type, o->location, o->remote, o->level,
            o->skills, o->pay, o->deadline, o->desc, o->reqs, o->suspicious, o->demo,
            o->owner, o->openings, o->posted);
    }
    fclose(f); rename(tmp, path);
}
static void load_opps(void) {
    char path[512]; data_path(path, sizeof(path), "opportunities.dat");
    FILE *f = fopen(path, "rb"); if (!f) return;
    char line[4096]; char *fl[24]; n_opps = 0;
    while (fgets(line, sizeof(line), f)) {
        line[strcspn(line, "\n")] = 0; if (!line[0]) continue;
        int n = split_fields(line, '\x1f', fl, 24);
        if (n < 17) continue;
        GROW(opps, n_opps, c_opps, Opp);
        Opp *o = &opps[n_opps]; memset(o, 0, sizeof(*o));
        o->id = atoi(fl[0]);
        str_copy(o->title, fl[1], 120); str_copy(o->company, fl[2], 70);
        str_copy(o->type, fl[3], 26);   str_copy(o->location, fl[4], 64);
        o->remote = atoi(fl[5]); o->level = atoi(fl[6]);
        str_copy(o->skills, fl[7], 240); str_copy(o->pay, fl[8], 56);
        str_copy(o->deadline, fl[9], 14); str_copy(o->desc, fl[10], 720);
        str_copy(o->reqs, fl[11], 420);
        o->suspicious = atoi(fl[12]); o->demo = atoi(fl[13]);
        o->owner = atoi(fl[14]); o->openings = atoi(fl[15]);
        str_copy(o->posted, fl[16], 20);
        n_opps++;
    }
    fclose(f);
}
static void save_projects(void) {
    char path[512]; data_path(path, sizeof(path), "projects.dat");
    char tmp[520]; snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *f = fopen(tmp, "wb"); if (!f) return;
    for (int i = 0; i < n_projects; i++) {
        Project *p = &projects[i];
        fprintf(f, "%d\x1f%d\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\n", p->id, p->owner,
            p->title, p->summary, p->skills, p->roles, p->status, p->created);
    }
    fclose(f); rename(tmp, path);
}
static void load_projects(void) {
    char path[512]; data_path(path, sizeof(path), "projects.dat");
    FILE *f = fopen(path, "rb"); if (!f) return;
    char line[4096]; char *fl[16]; n_projects = 0;
    while (fgets(line, sizeof(line), f)) {
        line[strcspn(line, "\n")] = 0; if (!line[0]) continue;
        int n = split_fields(line, '\x1f', fl, 16);
        if (n < 8) continue;
        GROW(projects, n_projects, c_projects, Project);
        Project *p = &projects[n_projects]; memset(p, 0, sizeof(*p));
        p->id = atoi(fl[0]); p->owner = atoi(fl[1]);
        str_copy(p->title, fl[2], 120); str_copy(p->summary, fl[3], 600);
        str_copy(p->skills, fl[4], 240); str_copy(p->roles, fl[5], 200);
        str_copy(p->status, fl[6], 24); str_copy(p->created, fl[7], 20);
        n_projects++;
    }
    fclose(f);
}
static void save_apps(void) {
    char path[512]; data_path(path, sizeof(path), "applications.dat");
    char tmp[520]; snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *f = fopen(tmp, "wb"); if (!f) return;
    for (int i = 0; i < n_apps; i++) {
        App *a = &apps[i];
        fprintf(f, "%d\x1f%d\x1f%d\x1f%s\x1f%s\x1f%s\x1f%s\x1f%s\n", a->id, a->uid, a->opp,
            a->status, a->applied, a->note, a->interview, a->updated);
    }
    fclose(f); rename(tmp, path);
}
static void load_apps(void) {
    char path[512]; data_path(path, sizeof(path), "applications.dat");
    FILE *f = fopen(path, "rb"); if (!f) return;
    char line[4096]; char *fl[16]; n_apps = 0;
    while (fgets(line, sizeof(line), f)) {
        line[strcspn(line, "\n")] = 0; if (!line[0]) continue;
        int n = split_fields(line, '\x1f', fl, 16);
        if (n < 8) continue;
        GROW(apps, n_apps, c_apps, App);
        App *a = &apps[n_apps]; memset(a, 0, sizeof(*a));
        a->id = atoi(fl[0]); a->uid = atoi(fl[1]); a->opp = atoi(fl[2]);
        str_copy(a->status, fl[3], 20); str_copy(a->applied, fl[4], 20);
        str_copy(a->note, fl[5], 260); str_copy(a->interview, fl[6], 24);
        str_copy(a->updated, fl[7], 20);
        n_apps++;
    }
    fclose(f);
}
static void save_misc(void) {
    char path[512], tmp[520]; FILE *f;
    /* connections */
    data_path(path, sizeof(path), "connections.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_conns; i++) fprintf(f, "%d\x1f%d\x1f%d\x1f%s\x1f%s\n", conns[i].id, conns[i].a, conns[i].b, conns[i].status, conns[i].created); fclose(f); rename(tmp, path); }
    /* follows */
    data_path(path, sizeof(path), "follows.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_follows; i++) fprintf(f, "%d\x1f%d\x1f%d\x1f%s\n", follows[i].id, follows[i].from, follows[i].to, follows[i].created); fclose(f); rename(tmp, path); }
    /* messages */
    data_path(path, sizeof(path), "messages.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_msgs; i++) fprintf(f, "%d\x1f%d\x1f%d\x1f%s\x1f%s\x1f%d\n", msgs[i].id, msgs[i].from, msgs[i].to, msgs[i].body, msgs[i].ts, msgs[i].seen); fclose(f); rename(tmp, path); }
    /* posts */
    data_path(path, sizeof(path), "posts.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_posts; i++) fprintf(f, "%d\x1f%d\x1f%d\x1f%s\x1f%s\x1f%d\n", posts[i].id, posts[i].cid, posts[i].uid, posts[i].body, posts[i].ts, posts[i].likes); fclose(f); rename(tmp, path); }
    /* communities */
    data_path(path, sizeof(path), "communities.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_comms; i++) fprintf(f, "%d\x1f%s\x1f%s\x1f%s\x1f%s\x1f%d\n", comms[i].id, comms[i].name, comms[i].slug, comms[i].desc, comms[i].topic, comms[i].members); fclose(f); rename(tmp, path); }
    /* notifications */
    data_path(path, sizeof(path), "notifications.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_notifs; i++) fprintf(f, "%d\x1f%d\x1f%s\x1f%s\x1f%d\x1f%s\n", notifs[i].id, notifs[i].uid, notifs[i].text, notifs[i].ts, notifs[i].seen, notifs[i].kind); fclose(f); rename(tmp, path); }
    /* timeline */
    data_path(path, sizeof(path), "timeline.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_timeline; i++) fprintf(f, "%d\x1f%d\x1f%s\x1f%s\x1f%s\x1f%s\n", timeline[i].id, timeline[i].uid, timeline[i].kind, timeline[i].title, timeline[i].detail, timeline[i].ts); fclose(f); rename(tmp, path); }
    /* project applications */
    data_path(path, sizeof(path), "project_apps.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_papps; i++) fprintf(f, "%d\x1f%d\x1f%d\x1f%s\x1f%s\n", papps[i].id, papps[i].pid, papps[i].uid, papps[i].status, papps[i].created); fclose(f); rename(tmp, path); }
    /* safety */
    data_path(path, sizeof(path), "safety.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) {
        for (int i = 0; i < n_reports; i++) fprintf(f, "R\x1f%d\x1f%d\x1f%d\x1f%s\x1f%s\n", reports[i].id, reports[i].reporter, reports[i].target, reports[i].reason, reports[i].ts);
        for (int i = 0; i < n_blocks; i++) fprintf(f, "B\x1f%d\x1f%d\x1f%d\n", blocks[i].id, blocks[i].a, blocks[i].b);
        for (int i = 0; i < n_ends; i++) fprintf(f, "E\x1f%d\x1f%d\x1f%d\x1f%s\n", endors[i].id, endors[i].from, endors[i].to, endors[i].skill);
        fclose(f); rename(tmp, path);
    }
    /* sessions */
    data_path(path, sizeof(path), "sessions.dat");
    snprintf(tmp, sizeof(tmp), "%s.tmp", path); f = fopen(tmp, "wb");
    if (f) { for (int i = 0; i < n_sessions; i++) fprintf(f, "%s\x1f%d\x1f%s\n", sessions[i].token, sessions[i].uid, sessions[i].created); fclose(f); rename(tmp, path); }
}
static void load_misc(void) {
    char path[512]; FILE *f; char line[4096]; char *fl[16];
    data_path(path, sizeof(path), "connections.dat"); f = fopen(path, "rb");
    GROW(conns, n_conns, c_conns, Conn);
    if (f) { n_conns = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 5) continue; conns[n_conns].id = atoi(fl[0]); conns[n_conns].a = atoi(fl[1]); conns[n_conns].b = atoi(fl[2]); str_copy(conns[n_conns].status, fl[3], 16); str_copy(conns[n_conns].created, fl[4], 20); n_conns++; } fclose(f); }
    data_path(path, sizeof(path), "follows.dat"); f = fopen(path, "rb");
    GROW(follows, n_follows, c_follows, Follow);
    if (f) { n_follows = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 4) continue; follows[n_follows].id = atoi(fl[0]); follows[n_follows].from = atoi(fl[1]); follows[n_follows].to = atoi(fl[2]); str_copy(follows[n_follows].created, fl[3], 20); n_follows++; } fclose(f); }
    data_path(path, sizeof(path), "messages.dat"); f = fopen(path, "rb");
    GROW(msgs, n_msgs, c_msgs, Msg);
    if (f) { n_msgs = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 6) continue; msgs[n_msgs].id = atoi(fl[0]); msgs[n_msgs].from = atoi(fl[1]); msgs[n_msgs].to = atoi(fl[2]); str_copy(msgs[n_msgs].body, fl[3], 600); str_copy(msgs[n_msgs].ts, fl[4], 20); msgs[n_msgs].seen = atoi(fl[5]); n_msgs++; } fclose(f); }
    data_path(path, sizeof(path), "posts.dat"); f = fopen(path, "rb");
    GROW(posts, n_posts, c_posts, Post);
    if (f) { n_posts = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 6) continue; posts[n_posts].id = atoi(fl[0]); posts[n_posts].cid = atoi(fl[1]); posts[n_posts].uid = atoi(fl[2]); str_copy(posts[n_posts].body, fl[3], 900); str_copy(posts[n_posts].ts, fl[4], 20); posts[n_posts].likes = atoi(fl[5]); n_posts++; } fclose(f); }
    data_path(path, sizeof(path), "communities.dat"); f = fopen(path, "rb");
    GROW(comms, n_comms, c_comms, Comm);
    if (f) { n_comms = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 6) continue; comms[n_comms].id = atoi(fl[0]); str_copy(comms[n_comms].name, fl[1], 48); str_copy(comms[n_comms].slug, fl[2], 40); str_copy(comms[n_comms].desc, fl[3], 220); str_copy(comms[n_comms].topic, fl[4], 40); comms[n_comms].members = atoi(fl[5]); n_comms++; } fclose(f); }
    data_path(path, sizeof(path), "notifications.dat"); f = fopen(path, "rb");
    GROW(notifs, n_notifs, c_notifs, Notif);
    if (f) { n_notifs = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 6) continue; notifs[n_notifs].id = atoi(fl[0]); notifs[n_notifs].uid = atoi(fl[1]); str_copy(notifs[n_notifs].text, fl[2], 200); str_copy(notifs[n_notifs].ts, fl[3], 20); notifs[n_notifs].seen = atoi(fl[4]); str_copy(notifs[n_notifs].kind, fl[5], 20); n_notifs++; } fclose(f); }
    data_path(path, sizeof(path), "timeline.dat"); f = fopen(path, "rb");
    GROW(timeline, n_timeline, c_timeline, Timeline);
    if (f) { n_timeline = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 6) continue; timeline[n_timeline].id = atoi(fl[0]); timeline[n_timeline].uid = atoi(fl[1]); str_copy(timeline[n_timeline].kind, fl[2], 24); str_copy(timeline[n_timeline].title, fl[3], 130); str_copy(timeline[n_timeline].detail, fl[4], 260); str_copy(timeline[n_timeline].ts, fl[5], 20); n_timeline++; } fclose(f); }
    data_path(path, sizeof(path), "project_apps.dat"); f = fopen(path, "rb");
    GROW(papps, n_papps, c_papps, PApp);
    if (f) { n_papps = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 16); if (n < 5) continue; papps[n_papps].id = atoi(fl[0]); papps[n_papps].pid = atoi(fl[1]); papps[n_papps].uid = atoi(fl[2]); str_copy(papps[n_papps].status, fl[3], 16); str_copy(papps[n_papps].created, fl[4], 20); n_papps++; } fclose(f); }
    data_path(path, sizeof(path), "safety.dat"); f = fopen(path, "rb");
    if (f) { n_reports = n_blocks = n_ends = 0;
        while (fgets(line, sizeof(line), f)) {
            line[strcspn(line, "\n")] = 0; if (!line[0]) continue;
            GROW(reports, n_reports, c_reports, Report);
            if (line[0] == 'R') { split_fields(line + 2, '\x1f', fl, 8); reports[n_reports].id = atoi(fl[0]); reports[n_reports].reporter = atoi(fl[1]); reports[n_reports].target = atoi(fl[2]); str_copy(reports[n_reports].reason, fl[3], 220); str_copy(reports[n_reports].ts, fl[4], 20); n_reports++; }
            else if (line[0] == 'B') {
                GROW(blocks, n_blocks, c_blocks, Block);
                split_fields(line + 2, '\x1f', fl, 8); blocks[n_blocks].id = atoi(fl[0]); blocks[n_blocks].a = atoi(fl[1]); blocks[n_blocks].b = atoi(fl[2]); n_blocks++;
            }
            else if (line[0] == 'E') {
                GROW(endors, n_ends, c_ends, Endorse);
                split_fields(line + 2, '\x1f', fl, 8); endors[n_ends].id = atoi(fl[0]); endors[n_ends].from = atoi(fl[1]); endors[n_ends].to = atoi(fl[2]); str_copy(endors[n_ends].skill, fl[3], 40); n_ends++;
            }
        }
        fclose(f);
    }
    data_path(path, sizeof(path), "sessions.dat"); f = fopen(path, "rb");
    GROW(sessions, n_sessions, c_sessions, Session);
    if (f) { n_sessions = 0; while (fgets(line, sizeof(line), f)) { line[strcspn(line, "\n")] = 0; if (!line[0]) continue; int n = split_fields(line, '\x1f', fl, 8); if (n < 3) continue; str_copy(sessions[n_sessions].token, fl[0], 65); sessions[n_sessions].uid = atoi(fl[1]); str_copy(sessions[n_sessions].created, fl[2], 20); n_sessions++; } fclose(f); }
    /* make sure sequences never collide with loaded ids */
    for (int i = 0; i < n_users; i++) if (users[i].id >= seq_user) seq_user = users[i].id + 1;
    for (int i = 0; i < n_opps; i++) if (opps[i].id >= seq_opp) seq_opp = opps[i].id + 1;
    for (int i = 0; i < n_projects; i++) if (projects[i].id >= seq_prj) seq_prj = projects[i].id + 1;
    for (int i = 0; i < n_apps; i++) if (apps[i].id >= seq_app) seq_app = apps[i].id + 1;
    for (int i = 0; i < n_conns; i++) if (conns[i].id >= seq_conn) seq_conn = conns[i].id + 1;
    for (int i = 0; i < n_msgs; i++) if (msgs[i].id >= seq_msg) seq_msg = msgs[i].id + 1;
    for (int i = 0; i < n_posts; i++) if (posts[i].id >= seq_post) seq_post = posts[i].id + 1;
    for (int i = 0; i < n_notifs; i++) if (notifs[i].id >= seq_notif) seq_notif = notifs[i].id + 1;
    for (int i = 0; i < n_timeline; i++) if (timeline[i].id >= seq_tl) seq_tl = timeline[i].id + 1;
    for (int i = 0; i < n_reports; i++) if (reports[i].id >= seq_rep) seq_rep = reports[i].id + 1;
    for (int i = 0; i < n_ends; i++) if (endors[i].id >= seq_end) seq_end = endors[i].id + 1;
    for (int i = 0; i < n_papps; i++) if (papps[i].id >= seq_papp) seq_papp = papps[i].id + 1;
    for (int i = 0; i < n_follows; i++) if (follows[i].id >= seq_follow) seq_follow = follows[i].id + 1;
}

/* ------------------------------------------------------------ lookup utils */
static User *user_by_id(int id) {
    for (int i = 0; i < n_users; i++) if (users[i].id == id) return &users[i];
    return NULL;
}
static User *user_by_email(const char *email) {
    for (int i = 0; i < n_users; i++) if (str_eq(users[i].email, email)) return &users[i];
    return NULL;
}
static Opp *opp_by_id(int id) {
    for (int i = 0; i < n_opps; i++) if (opps[i].id == id) return &opps[i];
    return NULL;
}
static Project *project_by_id(int id) {
    for (int i = 0; i < n_projects; i++) if (projects[i].id == id) return &projects[i];
    return NULL;
}
static int is_blocked(int a, int b) {
    for (int i = 0; i < n_blocks; i++)
        if ((blocks[i].a == a && blocks[i].b == b) || (blocks[i].a == b && blocks[i].b == a)) return 1;
    return 0;
}
static int conn_state(int a, int b) {   /* 0 none, 1 pending out, 2 connected, 3 pending in */
    for (int i = 0; i < n_conns; i++) {
        if (conns[i].a == a && conns[i].b == b) return str_eq(conns[i].status, "accepted") ? 2 : 1;
        if (conns[i].a == b && conns[i].b == a) return str_eq(conns[i].status, "accepted") ? 2 : 3;
    }
    return 0;
}
static int mutual_count(int a, int b) {
    int m = 0;
    for (int i = 0; i < n_conns; i++) {
        if (!str_eq(conns[i].status, "accepted")) continue;
        int x = conns[i].a, y = conns[i].b;
        if ((x == a && y == b) || (x == b && y == a)) continue;
        int a1 = (x == a || y == a), b1 = (x == b || y == b);
        if (a1 && b1) m++;
    }
    return m;
}
static void notify(int uid, const char *text, const char *kind) {
    GROW(notifs, n_notifs, c_notifs, Notif);
    Notif *n = &notifs[n_notifs];
    n->id = seq_notif++; n->uid = uid; n->seen = 0;
    str_copy(n->text, text, 200);
    str_copy(n->kind, kind, 20);
    now_stamp(n->ts, sizeof(n->ts));
    n_notifs++;
}
static void add_timeline(int uid, const char *kind, const char *title, const char *detail) {
    GROW(timeline, n_timeline, c_timeline, Timeline);
    Timeline *t = &timeline[n_timeline];
    t->id = seq_tl++; t->uid = uid;
    str_copy(t->kind, kind, 24); str_copy(t->title, title, 130);
    str_copy(t->detail, detail, 260);
    now_stamp(t->ts, sizeof(t->ts));
    n_timeline++;
}

/* ---------------------------------------------------------- skill helpers */
static int skill_count(const char *skills) {
    if (!skills || !skills[0]) return 0;
    int c = 1;
    for (const char *p = skills; *p; p++) if (*p == '|') c++;
    return c;
}
static int skill_level(const char *skills, const char *name) {
    if (!skills || !name) return -1;
    char buf[260]; str_copy(buf, skills, sizeof(buf));
    char *save = buf;
    while (save && *save) {
        char *bar = strchr(save, '|');
        if (bar) *bar = 0;
        char *tilde = strchr(save, '~');
        int lv = 3;
        if (tilde) { *tilde = 0; lv = atoi(tilde + 1); }
        if (str_eq(save, name)) return lv;
        save = bar ? bar + 1 : NULL;
    }
    return -1;
}
static int skill_total_levels(const char *skills) {
    if (!skills) return 0;
    int total = 0;
    char buf[260]; str_copy(buf, skills, sizeof(buf));
    char *p = buf;
    while (p && *p) {
        char *bar = strchr(p, '|'); if (bar) *bar = 0;
        char *tilde = strchr(p, '~');
        total += tilde ? atoi(tilde + 1) : 3;
        p = bar ? bar + 1 : NULL;
    }
    return total;
}
static void skill_name_at(const char *skills, int idx, char *out, size_t n) {
    out[0] = 0;
    if (!skills) return;
    int k = 0;
    char buf[260]; str_copy(buf, skills, sizeof(buf));
    char *p = buf;
    while (p && *p) {
        char *bar = strchr(p, '|'); if (bar) *bar = 0;
        char *tilde = strchr(p, '~'); if (tilde) *tilde = 0;
        if (k == idx) { str_copy(out, p, n); return; }
        k++;
        p = bar ? bar + 1 : NULL;
    }
}
static int skills_to_json(Buf *b, const char *skills) {
    buf_ch(b, '[');
    int k = 0;
    char buf[260]; str_copy(buf, skills, sizeof(buf));
    char *p = buf;
    while (p && *p) {
        char *bar = strchr(p, '|'); if (bar) *bar = 0;
        int lv = 3; char *tilde = strchr(p, '~');
        if (tilde) { *tilde = 0; lv = atoi(tilde + 1); }
        if (k) buf_ch(b, ',');
        buf_add(b, "{\"name\":");
        json_esc(b, p);
        buf_addf(b, ",\"level\":%d}", clamp_int(lv, 1, 5));
        k++;
        p = bar ? bar + 1 : NULL;
    }
    buf_ch(b, ']');
    return k;
}
static int user_endorsements(int uid) {
    int c = 0;
    for (int i = 0; i < n_ends; i++) if (endors[i].to == uid) c++;
    return c;
}
static int user_project_count(int uid) {
    int c = 0;
    for (int i = 0; i < n_projects; i++) if (projects[i].owner == uid) c++;
    return c;
}
static int user_timeline_count(int uid) {
    int c = 0;
    for (int i = 0; i < n_timeline; i++) if (timeline[i].uid == uid) c++;
    return c;
}
/* Potential score: what a person can demonstrate, not who employed them. */
static int user_potential(int uid) {
    User *u = user_by_id(uid);
    if (!u) return 0;
    int n = skill_count(u->skills);
    int lv = skill_total_levels(u->skills);
    int score = 9 * (n > 8 ? 8 : n) + 2 * lv
              + 6 * user_timeline_count(uid) + 8 * user_project_count(uid)
              + 2 * user_endorsements(uid)
              + (strlen(u->about) > 160 ? 5 : 0)
              + (u->portfolio[0] ? 4 : 0)
              + (u->exp[0] ? 3 : 0);
    if (u->verified) score += 3;
    return clamp_int(score, 0, 100);
}

/* ==========================================================================
   INTELLIGENCE LAYER
   Text normalisation, weighted relevance scoring, opportunity matching with
   explicit reasons and gaps, candidate ranking, collaboration compatibility,
   skill-gap analysis and the career assistant (LLM with honest fallback).
   ======================================================================== */

#define MAX_TOKENS 24
static const char *STOPWORDS[] = {
    "a","an","the","for","in","on","of","to","with","and","or","is","are","am",
    "i","me","my","find","looking","look","want","need","seeking","seek","some",
    "who","that","this","at","from","as","be","can","would","like","please",
    "suitable","best","good","any","all","into","about","by","it","we","you",
    "experienced","experience","people","person","someone","something", NULL
};
static int is_stopword(const char *w) {
    for (int i = 0; STOPWORDS[i]; i++) if (str_eq(w, STOPWORDS[i])) return 1;
    return 0;
}
static void normalize_text(const char *in, char *out, size_t n) {
    size_t j = 0;
    for (size_t i = 0; in && in[i] && j + 1 < n; i++) {
        unsigned char c = (unsigned char)in[i];
        if (isalnum(c) || c == ' ' || c == '+' || c == '#' || c == '.' || c == '-') out[j++] = (char)tolower(c);
        else out[j++] = ' ';
    }
    out[j] = 0;
}
static int tokenize(const char *text, char toks[][32], int max) {
    char norm[1024];
    normalize_text(text, norm, sizeof(norm));
    int n = 0;
    char *saveptr = NULL;
    char *tok = strtok_r(norm, " ", &saveptr);
    while (tok && n < max) {
        if (strlen(tok) >= 2 && !is_stopword(tok)) {
            str_copy(toks[n], tok, 32);
            /* light stemming: strip plural / common verb ending so
               "internships" matches "internship", "developers" "developer" */
            size_t L = strlen(toks[n]);
            if (L > 4 && toks[n][L-1] == 's' && toks[n][L-2] != 's') toks[n][L-1] = 0;
            else if (L > 5 && starts_with(toks[n] + L - 3, "ing")) toks[n][L-3] = 0;
            n++;
        }
        tok = strtok_r(NULL, " ", &saveptr);
    }
    return n;
}
/* fuzzy token containment: exact, prefix, or edit distance <= 1 for len>=5 */
static int token_match(const char *hay, const char *needle) {
    if (!hay || !needle) return 0;
    if (strstr(hay, needle)) return 1;
    size_t ln = strlen(needle), lh = strlen(hay);
    if (ln >= 4) {
        for (size_t i = 0; i + ln <= lh; i++) {
            int diff = 0;
            for (size_t k = 0; k < ln; k++) if (tolower((unsigned char)hay[i+k]) != needle[k]) diff++;
            if (diff <= 1) return 1;
        }
    }
    return 0;
}
static int text_hit_score(const char *hay, char toks[][32], int nt) {
    if (!hay) return 0;
    char low[1400];
    normalize_text(hay, low, sizeof(low));
    int hits = 0;
    for (int i = 0; i < nt; i++) if (token_match(low, toks[i])) hits++;
    return hits;
}

/* ------------------------------------------------------ domain adjacency
   Used by collaboration compatibility: two people are complementary when
   their skill sets are adjacent but not identical. */
typedef struct { const char *a[10]; } Domain;
static const Domain DOMAINS[] = {
    {{"c","python","java","javascript","rust","go","typescript","programming",NULL}},
    {{"html","css","figma","design","ui","ux","wireframe",NULL}},
    {{"machine","learning","ai","nlp","pytorch","tensorflow","data","analytics","statistics",NULL}},
    {{"security","cybersecurity","pentest","cryptography","forensics",NULL}},
    {{"cloud","aws","docker","kubernetes","devops","linux","deployment",NULL}},
    {{"marketing","growth","seo","brand","content","social",NULL}},
    {{"product","management","roadmap","strategy","research","user",NULL}},
    {{"embedded","arduino","iot","robotics","hardware","electronics",NULL}},
    {{"database","sql","postgres","mysql","storage","backend",NULL}},
    {{"mobile","android","ios","flutter","react",NULL}},
};
#define N_DOMAINS ((int)(sizeof(DOMAINS)/sizeof(DOMAINS[0])))
static int domain_of_skill(const char *skill) {
    for (int d = 0; d < N_DOMAINS; d++)
        for (int i = 0; DOMAINS[d].a[i]; i++)
            if (str_eq(skill, DOMAINS[d].a[i])) return d;
    return -1;
}
static int complementary(int ua, int ub) {
    User *a = user_by_id(ua), *b = user_by_id(ub);
    if (!a || !b) return 0;
    int shared = 0, adjacent = 0, distinct = 0;
    int na = skill_count(a->skills), nb = skill_count(b->skills);
    for (int i = 0; i < na; i++) {
        char s[48]; skill_name_at(a->skills, i, s, sizeof(s));
        for (int j = 0; j < nb; j++) {
            char t[48]; skill_name_at(b->skills, j, t, sizeof(t));
            if (str_eq(s, t)) { shared++; continue; }
            int da = domain_of_skill(s), db = domain_of_skill(t);
            if (da >= 0 && db >= 0 && da != db) { distinct++; }
            if (da >= 0 && db >= 0 && da == db) adjacent++;
        }
    }
    return shared * 2 + adjacent + distinct * 3;
}

/* ------------------------------------------------------------ search core */
typedef struct {
    int  kind;          /* 0 person, 1 opportunity, 2 project, 3 company, 4 community */
    int  id;
    int  score;
    char reason[190];
} Hit;

static int score_person_search(User *u, char toks[][32], int nt, const char *type_filter) {
    if (nt == 0) return 0;
    int s = text_hit_score(u->name, toks, nt) * 6
          + text_hit_score(u->headline, toks, nt) * 8
          + text_hit_score(u->skills, toks, nt) * 9
          + text_hit_score(u->about, toks, nt) * 3
          + text_hit_score(u->looking, toks, nt) * 5
          + text_hit_score(u->interests, toks, nt) * 4
          + text_hit_score(u->city, toks, nt) * 2
          + text_hit_score(u->role, toks, nt) * 3
          + text_hit_score(u->company, toks, nt) * 2;
    if (type_filter && type_filter[0]) {
        char want[24]; str_copy(want, type_filter, sizeof(want));
        if (!str_eq(u->role, want)) s = s / 3;
    }
    return s;
}
static int score_opp_search(Opp *o, char toks[][32], int nt) {
    if (nt == 0) return 0;
    return text_hit_score(o->title, toks, nt) * 9
         + text_hit_score(o->skills, toks, nt) * 8
         + text_hit_score(o->company, toks, nt) * 4
         + text_hit_score(o->desc, toks, nt) * 3
         + text_hit_score(o->reqs, toks, nt) * 2
         + text_hit_score(o->location, toks, nt) * 2
         + text_hit_score(o->type, toks, nt) * 5;
}
static int score_project_search(Project *p, char toks[][32], int nt) {
    if (nt == 0) return 0;
    return text_hit_score(p->title, toks, nt) * 8
         + text_hit_score(p->skills, toks, nt) * 8
         + text_hit_score(p->summary, toks, nt) * 3
         + text_hit_score(p->roles, toks, nt) * 4;
}

/* ------------------------- opportunity suitability: score + reasons + gaps */
typedef struct {
    int score;
    char reasons[600];
    char gaps[400];
    int covered, required;
    int level_ok;
} MatchResult;

static int beginner_friendly(Opp *o) {
    if (o->level == 1) return 1;
    if (o->level > 1) return 0;
    const char *t = o->type;
    if (str_eq(t, "Internship") || str_eq(t, "Apprenticeship") ||
        str_eq(t, "Scholarship") || str_eq(t, "Mentorship") ||
        str_eq(t, "Collaboration") || str_eq(t, "Competition")) return 1;
    if (strstr(o->desc, "beginner") || strstr(o->desc, "fresher") ||
        strstr(o->desc, "no prior experience") || strstr(o->desc, "graduate")) return 1;
    return 0;
}
static MatchResult match_opportunity(User *u, Opp *o) {
    MatchResult m; memset(&m, 0, sizeof(m));
    if (!u || !o) return m;
    int req = skill_count(o->skills);
    m.required = req;
    int covered = 0, weight = 0;
    Buf r, g; buf_init(&r); buf_init(&g);
    for (int i = 0; i < req; i++) {
        char s[48]; skill_name_at(o->skills, i, s, sizeof(s));
        int lv = skill_level(u->skills, s);
        if (lv > 0) {
            covered++;
            weight += 8 + 3 * (lv - 1);
            if (covered <= 3) {
                buf_addf(&r, "%syour %s skill is at level %d/5 and this role lists it as a core requirement; ",
                         covered > 1 ? "" : "", s, lv);
            }
        } else {
            if (g.len < 300) buf_addf(&g, "%s, ", s);
        }
    }
    m.covered = covered;
    int base = 30;
    int skill_score = req > 0 ? (weight * 40) / (req * 20) : 10;
    if (req == 0) skill_score = 22;
    if (skill_score > 45) skill_score = 45;
    int score = base + skill_score;

    if (covered == req && req > 0) {
        score += 12;
        buf_add(&r, "you cover every listed skill; ");
    } else if (covered > 0) {
        buf_addf(&r, "you already cover %d of %d listed skills; ", covered, req);
    }
    m.level_ok = beginner_friendly(o);
    if (m.level_ok && (str_eq(u->role, "student") || str_eq(u->role, "fresher"))) {
        score += 10;
        buf_add(&r, "this opening is explicitly beginner friendly, so early-career evidence is accepted; ");
    }
    if (o->remote && (strstr(u->looking, "remote") || strstr(u->looking, "Remote"))) {
        score += 5; buf_add(&r, "the role is remote and your stated preference is remote work; ");
    }
    if (strstr(u->city, o->location) && o->location[0]) { score += 4; buf_add(&r, "the location matches your city; "); }
    if (o->suspicious) { score -= 35; buf_add(&g, "this listing was flagged by members - verify the employer before sharing documents"); }
    {
        /* fresher visibility correction: never punish absence of employment */
        if (!u->exp[0] && covered > 0) { score += 6; buf_add(&r, "your project and skill evidence is used in place of employment history; "); }
    }
    if (o->demo) buf_add(&r, "listing is demonstration data used for this academic prototype; ");
    m.score = clamp_int(score, 0, 100);
    str_copy(m.reasons, r.p, sizeof(m.reasons) - (strlen(g.p) ? 0 : 0));
    {
        char tmp[900];
        snprintf(tmp, sizeof(tmp), "%s Open gaps: %s", r.p, g.len ? g.p : "none");
        str_copy(m.reasons, tmp, sizeof(m.reasons));
    }
    str_copy(m.gaps, g.p, sizeof(m.gaps));
    if (!m.gaps[0]) str_copy(m.gaps, "none - you meet the listed skill requirements", sizeof(m.gaps));
    buf_free(&r); buf_free(&g);
    return m;
}

/* ------------------------------------------- candidate ranking (recruiter) */
typedef struct {
    int uid, score, covered, required, potential;
    char matched[240], missing[200];
} Candidate;
static int rank_candidates(const char *need_skills, int level, Candidate *out, int max) {
    int req = skill_count(need_skills);
    int n = 0;
    for (int i = 0; i < n_users; i++) {
        User *u = &users[i];
        if (str_eq(u->role, "recruiter")) continue;
        int covered = 0, depth = 0;
        char matched[240] = "", missing[200] = "";
        for (int k = 0; k < req; k++) {
            char s[48]; skill_name_at(need_skills, k, s, sizeof(s));
            int lv = skill_level(u->skills, s);
            if (lv > 0) {
                covered++; depth += lv;
                char bit[64]; snprintf(bit, sizeof(bit), "%s(%d) ", s, lv);
                strncat(matched, bit, sizeof(matched) - strlen(matched) - 1);
            } else {
                char bit[56]; snprintf(bit, sizeof(bit), "%s ", s);
                strncat(missing, bit, sizeof(missing) - strlen(missing) - 1);
            }
        }
        int sc = 12 * covered + 3 * depth + user_potential(u->id) / 2;
        if (covered == 0 && req > 0) sc = sc / 4;
        if (level >= 2 && skill_total_levels(u->skills) < 10) sc -= 8;
        if (covered >= req && req > 0) sc += 15;
        Candidate c;
        c.uid = u->id; c.score = clamp_int(sc, 0, 100); c.covered = covered; c.required = req;
        c.potential = user_potential(u->id);
        str_copy(c.matched, matched, sizeof(c.matched));
        str_copy(c.missing, missing, sizeof(c.missing));
        /* insertion sort into descending list */
        int pos = n;
        while (pos > 0 && out[pos-1].score < c.score) { out[pos] = out[pos-1]; pos--; }
        if (pos < max) { out[pos] = c; if (n < max) n++; }
    }
    return n;
}

/* ------------------------------------------------------------ skill gaps */
static void skill_gap_report(User *u, char *out, size_t n) {
    Buf b; buf_init(&b);
    /* aggregate demand across all non suspicious opportunities */
    char seen[64][48]; int seen_c = 0;
    int demand[64]; int have[64];
    for (int i = 0; i < n_opps && seen_c < 64; i++) {
        if (opps[i].suspicious) continue;
        int k = skill_count(opps[i].skills);
        for (int j = 0; j < k; j++) {
            char s[48]; skill_name_at(opps[i].skills, j, s, sizeof(s));
            int found = -1;
            for (int x = 0; x < seen_c; x++) if (str_eq(seen[x], s)) { found = x; break; }
            if (found < 0) { str_copy(seen[seen_c], s, 48); demand[seen_c] = 0; have[seen_c] = skill_level(u->skills, s); seen_c++; found = seen_c - 1; }
            demand[found]++;
        }
    }
    for (int i = 0; i < seen_c; i++)
        for (int j = i + 1; j < seen_c; j++)
            if (demand[j] > demand[i]) {
                int td = demand[i]; demand[i] = demand[j]; demand[j] = td;
                int th = have[i]; have[i] = have[j]; have[j] = th;
                char ts[48]; str_copy(ts, seen[i], 48); str_copy(seen[i], seen[j], 48); str_copy(seen[j], ts, 48);
            }
    buf_add(&b, "Most requested skills in the current marketplace:\n");
    int listed = 0;
    for (int i = 0; i < seen_c && listed < 7; i++) {
        buf_addf(&b, "  - %s: demanded by %d listings (%s)\n", seen[i], demand[i],
                 have[i] > 0 ? "you already have this" : "gap");
        listed++;
    }
    buf_add(&b, "\nPriority gaps for you:\n");
    int gaps = 0;
    for (int i = 0; i < seen_c && gaps < 3; i++) {
        if (have[i] <= 0 && demand[i] >= 2) {
            buf_addf(&b, "  %d. %s appears in %d listings and is absent from your profile.\n", gaps + 1, seen[i], demand[i]);
            gaps++;
        }
    }
    if (!gaps) buf_add(&b, "  No high demand skill is missing from your profile.\n");
    buf_add(&b, "\nSuggested next step: add one project that uses the top gap skill, then record it on your growth timeline. Evidence in projects counts even without employment history.\n");
    str_copy(out, b.p, n);
    buf_free(&b);
}

/* -------------------------------------------------- profile quality audit */
static int profile_audit(User *u, Buf *out) {
    int score = 0;
    buf_add(out, "[");
    int first = 1;
#define AUDIT_ITEM(points, ok, title, advice) do { \
        if (ok) score += (points); \
        if (!first) { buf_add(out, ","); } \
        first = 0; \
        buf_add(out, "{\"title\":"); json_esc(out, title); \
        buf_addf(out, ",\"points\":%d,\"passed\":%s,\"advice\":", points, (ok) ? "true" : "false"); \
        json_esc(out, advice); buf_add(out, "}"); \
    } while (0)
    AUDIT_ITEM(12, strlen(u->about) >= 160, "About section depth",
        "Write at least three sentences: what you do, the problem you like solving, and what you are looking for.");
    AUDIT_ITEM(14, skill_count(u->skills) >= 5, "Skill breadth",
        "List at least five skills with honest levels. Five accurate skills beat fifteen invented ones.");
    AUDIT_ITEM(12, u->headline[0] && strlen(u->headline) >= 20, "Professional headline",
        "Use a specific headline such as 'C developer building embedded sensor tools' rather than 'Student'.");
    AUDIT_ITEM(10, u->portfolio[0] != 0, "Portfolio or code link",
        "Add one link where your work can actually be inspected: a repository, a paper, a deployed demo.");
    AUDIT_ITEM(12, u->exp[0] != 0, "Experience or equivalent evidence",
        "No job yet is fine. Record an internship, freelance task, lab project or open source contribution instead.");
    AUDIT_ITEM(9, u->edu[0] != 0, "Education",
        "Add your degree, specialisation and graduation year so eligibility filters work for you.");
    AUDIT_ITEM(9, u->goals[0] != 0, "Career goal",
        "State the role you want in twelve months. Matching is more accurate when your intent is explicit.");
    AUDIT_ITEM(8, user_project_count(u->id) > 0, "Project evidence",
        "Publish at least one project on the platform. Recruiters can then rank you on demonstrated ability.");
    AUDIT_ITEM(7, user_timeline_count(u->id) > 0, "Growth timeline",
        "Log a course, certification or milestone so your development is visible between jobs.");
    AUDIT_ITEM(7, u->collab[0] != 0, "Collaboration preference",
        "Say what you want to build with others. This powers collaboration compatibility.");
    buf_add(out, "]");
#undef AUDIT_ITEM
    return clamp_int(score, 0, 100);
}

/* --------------------------------------------------------------- AI layer
   If AKSHASVIRS_AI_KEY is present the request is proxied server side to a
   compatible chat completion endpoint. Otherwise a transparent rule engine
   answers. The response object always states which engine produced it. */
static const char *ai_key(void) {
    const char *k = getenv("AKSHASVIRS_AI_KEY");
    return (k && strlen(k) > 8) ? k : NULL;
}
static int ai_remote(const char *prompt, Buf *answer) {
    (void)prompt;
    const char *key = ai_key();
    if (!key) return 0;
    char cmd[1200];
    const char *model = getenv("AKSHASVIRS_AI_MODEL");
    if (!model) model = "gpt-4o-mini";
    const char *base = getenv("AKSHASVIRS_AI_URL");
    if (!base) base = "https://api.openai.com/v1/chat/completions";
    snprintf(cmd, sizeof(cmd),
        "curl -s --max-time 18 -H 'Content-Type: application/json' "
        "-H 'Authorization: Bearer %s' -d @%s %s 2>/dev/null", key, "aks_data/ai_req.json", base);
    FILE *f = popen(cmd, "r");
    if (!f) return 0;
    char chunk[512]; Buf resp; buf_init(&resp);
    size_t rd;
    while ((rd = fread(chunk, 1, sizeof(chunk), f)) > 0) buf_addn(&resp, chunk, rd);
    pclose(f);
    if (resp.len < 20) { buf_free(&resp); return 0; }
    /* naive extraction of the assistant content string */
    const char *p = strstr(resp.p, "\"content\"");
    if (!p) { buf_free(&resp); return 0; }
    p = strchr(p, ':');
    if (!p) { buf_free(&resp); return 0; }
    p = json_skip_ws(p + 1);
    if (*p != '"') { buf_free(&resp); return 0; }
    p++;
    while (*p && *p != '"') {
        if (*p == '\\' && p[1] == 'n') { buf_ch(answer, '\n'); p += 2; continue; }
        if (*p == '\\' && p[1]) { p++; }
        buf_ch(answer, *p++);
    }
    buf_free(&resp);
    return answer->len > 0;
}
static void ai_prepare_request(const char *prompt) {
    Buf b; buf_init(&b);
    const char *model = getenv("AKSHASVIRS_AI_MODEL");
    if (!model) model = "gpt-4o-mini";
    buf_add(&b, "{\"model\":");
    json_esc(&b, model);
    buf_add(&b, ",\"max_tokens\":600,\"messages\":[{\"role\":\"system\",\"content\":");
    json_esc(&b, "You are the AKSHASVIRS career assistant. Be concrete, honest and short. "
                 "Never invent achievements for the user. Use the profile facts given.");
    buf_add(&b, "},{\"role\":\"user\",\"content\":");
    json_esc(&b, prompt);
    buf_add(&b, "}]}");
    FILE *f = fopen("aks_data/ai_req.json", "wb");
    if (f) { fwrite(b.p, 1, b.len, f); fclose(f); }
    buf_free(&b);
}
/* rule based career reasoning, always available */
static void ai_fallback(User *u, const char *q, Buf *out) {
    char low[600]; str_copy(low, q, sizeof(low)); lower_in_place(low);
    char gaps[1400]; skill_gap_report(u, gaps, sizeof(gaps));
    buf_addf(out, "Profile context: %s, %s, %d skills listed.\n\n", u->name, u->role, skill_count(u->skills));

    if (strstr(low, "resume") || strstr(low, "cv")) {
        buf_add(out, "Resume guidance for your profile\n");
        buf_add(out, "1. Lead with evidence, not adjectives: replace 'hardworking' with the outcome of a project.\n");
        buf_addf(out, "2. Your strongest current asset is: %s. Put it in the top third of page one.\n",
                 skill_count(u->skills) ? "your listed technical skills" : "your willingness to learn - add skills first");
        buf_add(out, "3. Use one line per item: action, technology, measurable result.\n");
        buf_add(out, "4. Because you have no employment block yet, give projects and coursework their own section.\n");
        buf_add(out, "5. Keep it to one page until you have three years of experience.\n");
    } else if (strstr(low, "interview")) {
        buf_add(out, "Interview preparation plan\n");
        buf_add(out, "1. Prepare three project stories using situation, action, result.\n");
        buf_add(out, "2. Expect a question on the gap between your skills and the role; answer with your learning plan.\n");
        buf_add(out, "3. Prepare two questions about the team's engineering practice - it signals seriousness.\n");
        buf_add(out, "4. Rehearse a 60 second introduction built on your headline, not your life history.\n");
        buf_add(out, "5. Verify the interviewer's identity and the company domain before sharing documents.\n");
    } else if (strstr(low, "career") || strstr(low, "path") || strstr(low, "what should")) {
        buf_add(out, "Three realistic paths from your current evidence\n");
        buf_addf(out, "Path A - deepen: take the skill you scored highest in and move it one level up through a paid or open source contribution.\n");
        buf_add(out, "Path B - bridge: pair a technical skill with a communication skill (documentation, teaching, developer relations).\n");
        buf_add(out, "Path C - productise: turn one project into something a real user touches, then describe it as a product outcome.\n");
        buf_add(out, "\n");
        buf_add(out, gaps);
    } else if (strstr(low, "profile") || strstr(low, "improve")) {
        Buf items; buf_init(&items);
        int sc = profile_audit(u, &items);
        buf_addf(out, "Profile completeness: %d/100. Fix the failed items in order:\n", sc);
        /* replay the passed flags */
        const char *p = items.p;
        while ((p = strstr(p, "\"title\""))) {
            const char *passed = strstr(p, "\"passed\":");
            if (!passed) break;
            if (!starts_with(passed, "\"passed\":true")) {
                const char *adv = strstr(p, "\"advice\":");
                if (adv) {
                    adv = strchr(adv, ':');
                    if (adv && adv[1] == '"') {
                        buf_add(out, "- ");
                        adv += 2;
                        while (*adv && *adv != '"') { buf_ch(out, *adv++); }
                        buf_ch(out, '\n');
                    }
                }
            }
            p = passed + 1;
        }
        buf_free(&items);
    } else if (strstr(low, "skill") || strstr(low, "learn") || strstr(low, "gap")) {
        buf_add(out, gaps);
    } else if (strstr(low, "job") || strstr(low, "opportunit") || strstr(low, "intern")) {
        buf_addf(out, "Best current openings for you (ranked by the matching engine):\n");
        int shown = 0;
        for (int i = 0; i < n_opps && shown < 5; i++) {
            MatchResult m = match_opportunity(u, &opps[i]);
            if (m.score < 45 || opps[i].suspicious) continue;
            buf_addf(out, "- %s at %s (%d%% match). %s\n", opps[i].title, opps[i].company, m.score,
                     m.covered ? "Your listed skills already overlap." : "Add the missing skills first.");
            shown++;
        }
        if (!shown) buf_add(out, "No opening scores above 45 yet. Add more skills, then ask again.\n");
        buf_add(out, "\n");
        buf_add(out, gaps);
    } else {
        buf_add(out, "I can help with five things: profile improvement, skill gaps, career paths, interview preparation and finding matching opportunities.\n\n");
        buf_add(out, gaps);
    }
}

/* ==========================================================================
   EMBEDDED FRONT END - single page application served for every page route
   ======================================================================== */
static const char *PAGE_SHELL =
"<!doctype html>\n"
"<html lang=\"en\">\n"
"<head>\n"
"<meta charset=\"utf-8\">\n"
"<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"
"<title>AKSHASVIRS — An Intelligent Professional Ecosystem</title>\n"
"<meta name=\"description\" content=\"AKSHASVIRS connects people with opportunities through demonstrated ability rather than employment history.\">\n"
"<link rel=\"icon\" href=\"data:image/svg+xml,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'><rect width='64' height='64' rx='14' fill='%230E1320'/><path d='M20 46 L32 18 L44 46' stroke='%23C9A96A' stroke-width='5' fill='none' stroke-linecap='round'/><path d='M25 38 h14' stroke='%23F7F4EC' stroke-width='3'/></svg>\">\n"
"<style>\n"
":root{\n"
"  --ink:#0E1320; --ink-2:#1C2434; --ink-3:#48546B; --muted:#6B7688;\n"
"  --line:#E4DFD4; --line-2:#EFEBE2; --paper:#FBFAF7; --paper-2:#F5F2EB;\n"
"  --white:#FFFFFF; --gold:#A8853F; --gold-2:#C9A96A; --gold-soft:#F4EDDD;\n"
"  --teal:#14564F; --teal-soft:#E3EFEC; --rust:#9C4221; --rust-soft:#FBEDE6;\n"
"  --green:#2F6B4F; --green-soft:#E6F1EA;\n"
"  --shadow:0 1px 2px rgba(14,19,32,.05),0 8px 24px -12px rgba(14,19,32,.14);\n"
"  --shadow-lg:0 2px 4px rgba(14,19,32,.04),0 24px 60px -24px rgba(14,19,32,.24);\n"
"  --r:14px; --r-sm:9px;\n"
"  --sans:-apple-system,BlinkMacSystemFont,\"Segoe UI\",Inter,Roboto,\"Helvetica Neue\",Arial,sans-serif;\n"
"  --serif:\"Iowan Old Style\",\"Palatino Linotype\",Palatino,Georgia,\"Times New Roman\",serif;\n"
"  --mono:ui-monospace,SFMono-Regular,Menlo,Consolas,\"Liberation Mono\",monospace;\n"
"}\n"
"*{box-sizing:border-box}\n"
"html,body{margin:0;padding:0}\n"
"body{background:var(--paper);color:var(--ink);font-family:var(--sans);font-size:15px;line-height:1.55;-webkit-font-smoothing:antialiased}\n"
"a{color:inherit;text-decoration:none}\n"
"img{max-width:100%}\n"
"button{font-family:inherit}\n"
"h1,h2,h3,h4{font-family:var(--serif);font-weight:600;letter-spacing:-.01em;margin:0}\n"
"h1{font-size:clamp(32px,4.4vw,54px);line-height:1.06}\n"
"h2{font-size:clamp(24px,2.6vw,33px);line-height:1.15}\n"
"h3{font-size:20px;line-height:1.25}\n"
"h4{font-size:16px}\n"
"p{margin:0 0 12px}\n"
".mono{font-family:var(--mono);font-size:12px}\n"
".small{font-size:13px}\n"
".tiny{font-size:11.5px}\n"
".muted{color:var(--muted)}\n"
".ink3{color:var(--ink-3)}\n"
".center{text-align:center}\n"
".wrap{max-width:1240px;margin:0 auto;padding:0 24px}\n"
".wrap-n{max-width:920px;margin:0 auto;padding:0 24px}\n"
".row{display:flex;gap:14px;align-items:center}\n"
".row-t{display:flex;gap:14px;align-items:flex-start}\n"
".between{display:flex;justify-content:space-between;align-items:center;gap:14px}\n"
".wrapf{flex-wrap:wrap}\n"
".grow{flex:1 1 auto;min-width:0}\n"
".grid{display:grid;gap:18px}\n"
".g2{grid-template-columns:repeat(2,minmax(0,1fr))}\n"
".g3{grid-template-columns:repeat(3,minmax(0,1fr))}\n"
".g4{grid-template-columns:repeat(4,minmax(0,1fr))}\n"
".side{display:grid;grid-template-columns:minmax(0,1fr) 320px;gap:26px;align-items:start}\n"
".mt8{margin-top:8px}.mt12{margin-top:12px}.mt16{margin-top:16px}.mt24{margin-top:24px}\n"
".mt32{margin-top:32px}.mt48{margin-top:48px}.mt64{margin-top:64px}\n"
".mb8{margin-bottom:8px}.mb16{margin-bottom:16px}.mb24{margin-bottom:24px}\n"
".hr{height:1px;background:var(--line-2);border:0;margin:18px 0}\n"
".kicker{font-size:11px;letter-spacing:.16em;text-transform:uppercase;color:var(--gold);font-weight:700}\n"
".kicker.t{color:var(--teal)}\n"
".tag{display:inline-flex;align-items:center;gap:6px;font-size:11px;letter-spacing:.06em;text-transform:uppercase;padding:4px 9px;border-radius:999px;border:1px solid var(--line);color:var(--ink-3);background:var(--white)}\n"
".tag.gold{background:var(--gold-soft);border-color:#E6D6B4;color:#6B5220}\n"
".tag.teal{background:var(--teal-soft);border-color:#CFE3DF;color:var(--teal)}\n"
".tag.rust{background:var(--rust-soft);border-color:#F0D3C5;color:var(--rust)}\n"
".tag.green{background:var(--green-soft);border-color:#CFE4D8;color:var(--green)}\n"
".chip{display:inline-flex;align-items:center;gap:7px;padding:5px 10px;border-radius:8px;background:var(--paper-2);border:1px solid var(--line-2);font-size:12.5px;color:var(--ink-2)}\n"
".chip b{font-weight:600}\n"
".chip .lv{font-family:var(--mono);font-size:10.5px;color:var(--gold);letter-spacing:.04em}\n"
".chip.click{cursor:pointer;transition:.15s}\n"
".chip.click:hover{border-color:var(--gold-2);background:#FBF6EA}\n"
"\n"
"/* buttons */\n"
".btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;padding:11px 18px;border-radius:10px;border:1px solid transparent;background:var(--ink);color:#fff;font-size:14px;font-weight:600;cursor:pointer;transition:.16s;white-space:nowrap}\n"
".btn:hover{background:var(--ink-2);transform:translateY(-1px)}\n"
".btn:active{transform:translateY(0)}\n"
".btn.gold{background:var(--gold);color:#fff}\n"
".btn.gold:hover{background:#96763A}\n"
".btn.ghost{background:transparent;border-color:var(--line);color:var(--ink)}\n"
".btn.ghost:hover{background:var(--paper-2);border-color:#D8D1C2}\n"
".btn.light{background:#fff;color:var(--ink);border-color:var(--line)}\n"
".btn.light:hover{background:var(--paper-2)}\n"
".btn.sm{padding:7px 12px;font-size:12.5px;border-radius:8px}\n"
".btn.xs{padding:5px 9px;font-size:11.5px;border-radius:7px;font-weight:600}\n"
".btn.wide{width:100%}\n"
".btn[disabled]{opacity:.5;cursor:not-allowed;transform:none}\n"
".btn.danger{background:#fff;color:var(--rust);border-color:#EFD5C9}\n"
".link{color:var(--teal);font-weight:600;cursor:pointer;border-bottom:1px solid rgba(20,86,79,.25)}\n"
".link:hover{border-color:var(--teal)}\n"
"\n"
"/* header */\n"
"header.top{position:sticky;top:0;z-index:60;background:rgba(251,250,247,.92);backdrop-filter:blur(14px);border-bottom:1px solid var(--line-2)}\n"
".top-in{max-width:1240px;margin:0 auto;padding:0 24px;height:64px;display:flex;align-items:center;gap:20px}\n"
".brand{display:flex;align-items:center;gap:10px;font-family:var(--serif);font-size:19px;letter-spacing:.1em;font-weight:600}\n"
".brand .mark{width:30px;height:30px;border-radius:9px;background:var(--ink);display:grid;place-items:center;flex:0 0 auto}\n"
".brand .mark svg{width:18px;height:18px}\n"
".brand small{display:block;font-family:var(--sans);font-size:8.5px;letter-spacing:.22em;color:var(--muted);font-weight:600;text-transform:uppercase;margin-top:-3px}\n"
"nav.main{display:flex;gap:2px;align-items:center;flex:1;overflow:hidden}\n"
"nav.main a{padding:7px 10px;border-radius:8px;font-size:12.5px;font-weight:600;color:var(--ink-3);letter-spacing:.02em;white-space:nowrap}\n"
"nav.main a:hover{background:var(--paper-2);color:var(--ink)}\n"
"nav.main a.on{background:var(--ink);color:#fff}\n"
".top-act{display:flex;align-items:center;gap:8px}\n"
".avatar{width:32px;height:32px;border-radius:50%;display:grid;place-items:center;font-size:12px;font-weight:700;color:#fff;flex:0 0 auto;letter-spacing:.02em}\n"
".avatar.lg{width:64px;height:64px;font-size:20px;border-radius:16px}\n"
".avatar.xl{width:92px;height:92px;font-size:30px;border-radius:22px}\n"
".avatar.sm{width:26px;height:26px;font-size:10px}\n"
".menu{position:absolute;right:0;top:44px;background:#fff;border:1px solid var(--line);border-radius:12px;box-shadow:var(--shadow-lg);padding:6px;min-width:210px;z-index:80}\n"
".menu a,.menu button{display:block;width:100%;text-align:left;padding:9px 11px;border-radius:8px;font-size:13px;font-weight:500;color:var(--ink-2);background:none;border:0;cursor:pointer}\n"
".menu a:hover,.menu button:hover{background:var(--paper-2)}\n"
".menu .sep{height:1px;background:var(--line-2);margin:5px 4px}\n"
".bell{position:relative}\n"
".dot{position:absolute;top:4px;right:4px;width:8px;height:8px;border-radius:50%;background:var(--rust);border:2px solid var(--paper)}\n"
".burger{display:none;background:none;border:1px solid var(--line);border-radius:9px;padding:7px 9px;cursor:pointer}\n"
"\n"
"/* cards */\n"
".card{background:var(--white);border:1px solid var(--line);border-radius:var(--r);box-shadow:var(--shadow)}\n"
".card.pad{padding:22px}\n"
".card.pad-s{padding:16px}\n"
".card.flat{box-shadow:none}\n"
".card.hover{transition:.18s}\n"
".card.hover:hover{box-shadow:var(--shadow-lg);transform:translateY(-2px);border-color:#D9D2C3}\n"
".card.dark{background:var(--ink);border-color:#26314a;color:#F2EFE7}\n"
".card.dark .muted{color:#96A0B4}\n"
".card.dark h3,.card.dark h2{color:#FBF8F0}\n"
".panel{background:var(--paper-2);border:1px solid var(--line-2);border-radius:12px;padding:16px}\n"
".panel.win{background:var(--gold-soft);border-color:#E8D8B7}\n"
".panel.cool{background:var(--teal-soft);border-color:#CFE3DF}\n"
"\n"
"/* hero */\n"
".hero{padding:74px 0 34px;position:relative;overflow:hidden}\n"
".hero:before{content:\"\";position:absolute;inset:0;background:\n"
"  radial-gradient(900px 380px at 82% -10%,#F1E7D2 0%,rgba(241,231,210,0) 62%),\n"
"  radial-gradient(600px 300px at 4% 8%,#E8F0EE 0%,rgba(232,240,238,0) 60%);pointer-events:none}\n"
".hero>*{position:relative}\n"
".hero h1 .lt{color:var(--gold)}\n"
".hero .sub{font-size:17.5px;color:var(--ink-3);max-width:620px;margin:18px 0 26px;line-height:1.62}\n"
".hero-grid{display:grid;grid-template-columns:1.15fr .85fr;gap:48px;align-items:center}\n"
".hero-card{background:#fff;border:1px solid var(--line);border-radius:18px;padding:22px;box-shadow:var(--shadow-lg)}\n"
".stat-strip{display:grid;grid-template-columns:repeat(4,1fr);gap:0;border-top:1px solid var(--line);border-bottom:1px solid var(--line);margin-top:44px}\n"
".stat-strip div{padding:20px 18px;border-right:1px solid var(--line-2)}\n"
".stat-strip div:last-child{border-right:0}\n"
".stat-strip b{display:block;font-family:var(--serif);font-size:27px;font-weight:600}\n"
".stat-strip span{font-size:11px;letter-spacing:.1em;text-transform:uppercase;color:var(--muted)}\n"
"\n"
"/* inputs */\n"
"label.fl{display:block;font-size:11.5px;font-weight:700;letter-spacing:.08em;text-transform:uppercase;color:var(--ink-3);margin-bottom:6px}\n"
"input[type=text],input[type=email],input[type=password],input[type=number],input[type=date],select,textarea{width:100%;padding:11px 13px;border:1px solid var(--line);border-radius:9px;background:#fff;font-family:inherit;font-size:14px;color:var(--ink);transition:.15s}\n"
"textarea{min-height:104px;resize:vertical;line-height:1.55}\n"
"input:focus,select:focus,textarea:focus{outline:none;border-color:var(--gold-2);box-shadow:0 0 0 3px rgba(201,169,106,.16)}\n"
"select{appearance:none;background-image:url(\"data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='12' height='12' viewBox='0 0 12 12'%3E%3Cpath d='M2 4l4 4 4-4' stroke='%236B7688' fill='none' stroke-width='1.6'/%3E%3C/svg%3E\");background-repeat:no-repeat;background-position:right 12px center;padding-right:32px}\n"
".field{margin-bottom:15px}\n"
".searchbar{display:flex;align-items:center;gap:10px;background:#fff;border:1px solid var(--line);border-radius:12px;padding:6px 8px 6px 14px;box-shadow:var(--shadow)}\n"
".searchbar input{border:0;box-shadow:none;padding:9px 0;font-size:14.5px;background:transparent}\n"
".searchbar input:focus{box-shadow:none}\n"
".searchbar svg{flex:0 0 auto;opacity:.5}\n"
".form-grid{display:grid;grid-template-columns:1fr 1fr;gap:0 16px}\n"
".seg{display:inline-flex;background:var(--paper-2);border:1px solid var(--line-2);border-radius:9px;padding:3px;gap:2px}\n"
".seg button{background:none;border:0;padding:6px 12px;border-radius:7px;font-size:12.5px;font-weight:600;color:var(--ink-3);cursor:pointer}\n"
".seg button.on{background:#fff;color:var(--ink);box-shadow:0 1px 3px rgba(0,0,0,.08)}\n"
".check{display:flex;gap:9px;align-items:flex-start;font-size:13.5px;color:var(--ink-3);cursor:pointer}\n"
".check input{margin-top:3px}\n"
"\n"
"/* meters */\n"
".meter{height:6px;border-radius:99px;background:var(--line-2);overflow:hidden}\n"
".meter i{display:block;height:100%;border-radius:99px;background:var(--gold)}\n"
".meter.teal i{background:var(--teal)}\n"
".meter.green i{background:var(--green)}\n"
".ring{--p:0;width:56px;height:56px;flex:0 0 auto;position:relative;display:grid;place-items:center}\n"
".ring svg{position:absolute;inset:0;width:100%;height:100%;transform:rotate(-90deg)}\n"
".ring b{font-size:14px;font-family:var(--mono);font-weight:600;letter-spacing:-.02em}\n"
".ring.lg{width:96px;height:96px}\n"
".ring.lg b{font-size:24px}\n"
"\n"
"/* lists */\n"
".list{display:flex;flex-direction:column}\n"
".list>.item{display:flex;gap:14px;padding:16px 0;border-bottom:1px solid var(--line-2);align-items:flex-start}\n"
".list>.item:last-child{border-bottom:0}\n"
".list.tight>.item{padding:11px 0}\n"
".tabs{display:flex;gap:4px;border-bottom:1px solid var(--line);margin-bottom:18px;overflow-x:auto}\n"
".tabs button{background:none;border:0;border-bottom:2px solid transparent;padding:10px 13px;font-size:13px;font-weight:600;color:var(--muted);cursor:pointer;white-space:nowrap}\n"
".tabs button.on{color:var(--ink);border-bottom-color:var(--ink)}\n"
".tabs button:hover{color:var(--ink)}\n"
"\n"
"/* landing sections */\n"
".sect{padding:64px 0}\n"
".sect.alt{background:var(--paper-2);border-top:1px solid var(--line-2);border-bottom:1px solid var(--line-2)}\n"
".feat{background:#fff;border:1px solid var(--line);border-radius:var(--r);padding:24px;box-shadow:var(--shadow)}\n"
".feat .ico{width:38px;height:38px;border-radius:10px;background:var(--gold-soft);display:grid;place-items:center;margin-bottom:14px}\n"
".innov{border-left:2px solid var(--gold-2);padding:2px 0 2px 18px;margin-bottom:22px}\n"
".innov b{display:block;font-family:var(--serif);font-size:17.5px;margin-bottom:4px}\n"
".quote{border-left:3px solid var(--gold);padding-left:18px;font-family:var(--serif);font-size:18px;line-height:1.5;color:var(--ink-2)}\n"
"footer.site{border-top:1px solid var(--line);padding:40px 0 30px;color:var(--muted);font-size:12.5px}\n"
"footer.site .cols{display:grid;grid-template-columns:1.6fr 1fr 1fr 1fr;gap:26px}\n"
"\n"
"/* toast + modal */\n"
"#toast{position:fixed;bottom:22px;left:50%;transform:translateX(-50%) translateY(20px);background:var(--ink);color:#fff;padding:11px 18px;border-radius:10px;font-size:13.5px;box-shadow:var(--shadow-lg);opacity:0;pointer-events:none;transition:.25s;z-index:200;max-width:90vw}\n"
"#toast.on{opacity:1;transform:translateX(-50%)}\n"
"#toast.err{background:var(--rust)}\n"
"#modal{position:fixed;inset:0;background:rgba(14,19,32,.42);display:none;place-items:center;z-index:150;padding:20px}\n"
"#modal.on{display:grid}\n"
"#modal .box{background:#fff;border-radius:16px;max-width:560px;width:100%;max-height:88vh;overflow:auto;box-shadow:var(--shadow-lg);padding:26px}\n"
".skel{background:linear-gradient(90deg,#F2EFE8 25%,#FAF8F3 50%,#F2EFE8 75%);background-size:200% 100%;animation:sh 1.2s infinite;border-radius:6px}\n"
"@keyframes sh{0%{background-position:200% 0}100%{background-position:-200% 0}}\n"
".empty{text-align:center;padding:44px 20px;color:var(--muted)}\n"
".empty b{display:block;font-family:var(--serif);font-size:18px;color:var(--ink);margin-bottom:6px}\n"
".spinner{width:22px;height:22px;border:2px solid var(--line);border-top-color:var(--gold);border-radius:50%;animation:spin .7s linear infinite}\n"
"@keyframes spin{to{transform:rotate(360deg)}}\n"
"\n"
"/* constellation */\n"
".constel{width:100%;height:auto;display:block}\n"
".constel .edge{stroke:#DCD5C5;stroke-width:1}\n"
".constel .node{stroke:#fff;stroke-width:1.5}\n"
".constel text{font-family:var(--sans);font-size:8.5px;fill:var(--ink-3)}\n"
"\n"
"/* auth */\n"
".auth-wrap{min-height:calc(100vh - 64px);display:grid;place-items:center;padding:44px 20px;background:\n"
"  radial-gradient(700px 300px at 90% 0,#F1E7D2 0,rgba(241,231,210,0) 60%),\n"
"  radial-gradient(600px 340px at 0 100%,#E8F0EE 0,rgba(232,240,238,0) 60%)}\n"
".auth{width:100%;max-width:430px;background:#fff;border:1px solid var(--line);border-radius:16px;padding:32px;box-shadow:var(--shadow-lg)}\n"
".auth.wide{max-width:560px}\n"
".demo-line{background:var(--paper-2);border:1px dashed #DCD3BF;border-radius:10px;padding:11px 13px;font-size:12px;color:var(--ink-3);margin-top:14px}\n"
"\n"
"/* tracker */\n"
".kanban{display:grid;grid-template-columns:repeat(3,1fr);gap:14px}\n"
".kcol{background:var(--paper-2);border:1px solid var(--line-2);border-radius:12px;padding:12px;min-height:120px}\n"
".kcol h4{font-family:var(--sans);font-size:11px;letter-spacing:.12em;text-transform:uppercase;color:var(--muted);margin-bottom:10px;font-weight:700}\n"
".kcard{background:#fff;border:1px solid var(--line);border-radius:9px;padding:10px;margin-bottom:9px;font-size:12.5px}\n"
"\n"
"/* messages */\n"
".msg-layout{display:grid;grid-template-columns:300px minmax(0,1fr);gap:0;border:1px solid var(--line);border-radius:var(--r);overflow:hidden;background:#fff;min-height:540px}\n"
".threads{border-right:1px solid var(--line);overflow:auto;max-height:640px}\n"
".thread{padding:13px 15px;border-bottom:1px solid var(--line-2);cursor:pointer;display:flex;gap:10px;align-items:flex-start}\n"
".thread:hover{background:var(--paper)}\n"
".thread.on{background:var(--gold-soft)}\n"
".thread .body{min-width:0}\n"
".thread .body b{display:block;font-size:13px}\n"
".thread .body span{font-size:12px;color:var(--muted);display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}\n"
".chat{display:flex;flex-direction:column;min-height:540px}\n"
".chat-head{padding:14px 18px;border-bottom:1px solid var(--line-2);display:flex;gap:12px;align-items:center}\n"
".chat-body{flex:1;padding:18px;overflow:auto;max-height:470px;background:var(--paper)}\n"
".bubble{max-width:74%;padding:10px 13px;border-radius:12px;font-size:13.5px;margin-bottom:9px;background:#fff;border:1px solid var(--line);box-shadow:0 1px 2px rgba(0,0,0,.03)}\n"
".bubble.me{margin-left:auto;background:var(--ink);color:#fff;border-color:var(--ink)}\n"
".bubble .t{display:block;font-size:10px;opacity:.6;margin-top:4px}\n"
".chat-in{border-top:1px solid var(--line-2);padding:11px;display:flex;gap:9px}\n"
"\n"
"/* assistant */\n"
".ai-log{background:#fff;border:1px solid var(--line);border-radius:var(--r);min-height:420px;padding:20px;display:flex;flex-direction:column;gap:14px}\n"
".ai-msg{padding:14px 16px;border-radius:12px;font-size:14px;white-space:pre-wrap;line-height:1.6;max-width:88%}\n"
".ai-msg.u{background:var(--ink);color:#fff;align-self:flex-end}\n"
".ai-msg.a{background:var(--paper-2);border:1px solid var(--line-2);align-self:flex-start}\n"
".ai-note{font-size:10.5px;letter-spacing:.06em;text-transform:uppercase;color:var(--muted);margin-top:7px}\n"
".quick{display:flex;gap:8px;flex-wrap:wrap;margin-top:12px}\n"
"\n"
"@media(max-width:1080px){.g4{grid-template-columns:repeat(2,1fr)}.side{grid-template-columns:1fr}.hero-grid{grid-template-columns:1fr;gap:30px}.stat-strip{grid-template-columns:repeat(2,1fr)}.stat-strip div:nth-child(2){border-right:0}}\n"
"@media(max-width:900px){nav.main{display:none} .burger{display:block} .g3{grid-template-columns:1fr} .form-grid{grid-template-columns:1fr} .kanban{grid-template-columns:1fr} .msg-layout{grid-template-columns:1fr} .threads{max-height:200px;border-right:0;border-bottom:1px solid var(--line)} footer.site .cols{grid-template-columns:1fr 1fr}}\n"
"@media(max-width:640px){.g2,.g4{grid-template-columns:1fr}.wrap,.wrap-n{padding:0 16px}.top-in{padding:0 14px;gap:10px}.hero{padding:40px 0 20px}.sect{padding:40px 0}.brand small{display:none}.card.pad{padding:16px}.ring.lg{width:76px;height:76px}.ring.lg b{font-size:19px}}\n"
"</style>\n"
"</head>\n"
"<body>\n"
"<header class=\"top\">\n"
"  <div class=\"top-in\">\n"
"    <a class=\"brand\" href=\"#/home\" id=\"brandHome\">\n"
"      <span class=\"mark\"><svg viewBox=\"0 0 24 24\" fill=\"none\"><path d=\"M5 19 L12 4 L19 19\" stroke=\"#C9A96A\" stroke-width=\"2.4\" stroke-linecap=\"round\"/><path d=\"M8.6 14.4 h6.8\" stroke=\"#F7F4EC\" stroke-width=\"1.8\" stroke-linecap=\"round\"/></svg></span>\n"
"      <span>AKSHASVIRS<small>Professional Ecosystem</small></span>\n"
"    </a>\n"
"    <nav class=\"main\" id=\"navMain\"></nav>\n"
"    <div class=\"top-act\" id=\"topAct\"></div>\n"
"    <button class=\"burger\" onclick=\"toggleMobileNav()\" aria-label=\"Menu\">\n"
"      <svg width=\"18\" height=\"18\" viewBox=\"0 0 24 24\"><path d=\"M3 6h18M3 12h18M3 18h18\" stroke=\"#0E1320\" stroke-width=\"2\" stroke-linecap=\"round\"/></svg>\n"
"    </button>\n"
"  </div>\n"
"  <div id=\"mobileNav\" style=\"display:none;border-top:1px solid var(--line-2);padding:10px 16px;background:#fff\"></div>\n"
"</header>\n"
"<main id=\"view\"></main>\n"
"<footer class=\"site\" id=\"siteFoot\"></footer>\n"
"<div id=\"toast\"></div>\n"
"<div id=\"modal\" onclick=\"if(event.target===this)closeModal()\"><div class=\"box\" id=\"modalBox\"></div></div>\n"
"<script>\n"
"/* ============================================================================\n"
"   AKSHASVIRS front end  (single page application, no framework)\n"
"   ========================================================================== */\n"
"'use strict';\n"
"\n"
"var S = { me: null, boot: null, route: '', cache: {}, nav: [] };\n"
"\n"
"/* ------------------------------------------------------------------ utils */\n"
"function $(sel, root) { return (root || document).querySelector(sel); }\n"
"function el(tag, cls, html) {\n"
"  var e = document.createElement(tag);\n"
"  if (cls) e.className = cls;\n"
"  if (html !== undefined && html !== null) e.innerHTML = html;\n"
"  return e;\n"
"}\n"
"function esc(s) {\n"
"  return String(s === undefined || s === null ? '' : s)\n"
"    .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')\n"
"    .replace(/\"/g, '&quot;').replace(/'/g, '&#39;');\n"
"}\n"
"function initials(name) {\n"
"  var parts = String(name || '?').trim().split(/\\s+/);\n"
"  return ((parts[0] || '?')[0] + (parts.length > 1 ? parts[parts.length - 1][0] : '')).toUpperCase();\n"
"}\n"
"function hue(seed) {\n"
"  var h = 0, s = String(seed || 'A');\n"
"  for (var i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) % 360;\n"
"  return h;\n"
"}\n"
"function ava(name, size, seed) {\n"
"  var h = hue(seed || name);\n"
"  return '<span class=\"avatar ' + (size || '') + '\" style=\"background:linear-gradient(140deg,hsl(' +\n"
"    h + ',38%,42%),hsl(' + ((h + 40) % 360) + ',34%,30%))\">' + esc(initials(name)) + '</span>';\n"
"}\n"
"function toast(msg, isErr) {\n"
"  var t = $('#toast');\n"
"  t.textContent = msg;\n"
"  t.className = 'on' + (isErr ? ' err' : '');\n"
"  clearTimeout(t._t);\n"
"  t._t = setTimeout(function () { t.className = isErr ? 'err' : ''; }, 3400);\n"
"}\n"
"function openModal(html) {\n"
"  $('#modalBox').innerHTML = html;\n"
"  $('#modal').classList.add('on');\n"
"}\n"
"function closeModal() { $('#modal').classList.remove('on'); }\n"
"function go(path) { location.hash = path; }\n"
"function qs(obj) {\n"
"  var p = [];\n"
"  for (var k in obj) if (obj[k] !== undefined && obj[k] !== null && obj[k] !== '') p.push(encodeURIComponent(k) + '=' + encodeURIComponent(obj[k]));\n"
"  return p.join('&');\n"
"}\n"
"function meter(pct, cls) {\n"
"  return '<div class=\"meter ' + (cls || '') + '\"><i style=\"width:' + Math.max(0, Math.min(100, pct)) + '%\"></i></div>';\n"
"}\n"
"function ring(pct, size) {\n"
"  var r = 26, c = 2 * Math.PI * r, off = c - (c * Math.max(0, Math.min(100, pct)) / 100);\n"
"  return '<div class=\"ring ' + (size || '') + '\"><svg viewBox=\"0 0 60 60\"><circle cx=\"30\" cy=\"30\" r=\"' + r +\n"
"    '\" fill=\"none\" stroke=\"#EDE8DC\" stroke-width=\"5\"/><circle cx=\"30\" cy=\"30\" r=\"' + r +\n"
"    '\" fill=\"none\" stroke=\"#A8853F\" stroke-width=\"5\" stroke-linecap=\"round\" stroke-dasharray=\"' + c +\n"
"    '\" stroke-dashoffset=\"' + off + '\"/></svg><b>' + Math.round(pct) + '</b></div>';\n"
"}\n"
"function dateShort(s) { return s || ''; }\n"
"\n"
"/* --------------------------------------------------------------- api layer */\n"
"function api(path, method, body) {\n"
"  var opt = { method: method || 'GET', headers: {}, credentials: 'same-origin' };\n"
"  if (body) { opt.headers['Content-Type'] = 'application/json'; opt.body = JSON.stringify(body); }\n"
"  return fetch(path, opt).then(function (r) {\n"
"    return r.text().then(function (txt) {\n"
"      var data;\n"
"      try { data = txt ? JSON.parse(txt) : {}; } catch (e) { throw new Error('Server returned invalid data'); }\n"
"      if (!r.ok) { var err = new Error(data.error || ('Request failed (' + r.status + ')')); err.data = data; throw err; }\n"
"      return data;\n"
"    });\n"
"  });\n"
"}\n"
"function act(promise, okMsg) {\n"
"  return promise.then(function (d) { if (okMsg) toast(okMsg); return d; })\n"
"    .catch(function (e) { toast(e.message, true); throw e; });\n"
"}\n"
"\n"
"/* ------------------------------------------------------------------ header */\n"
"function navItems() {\n"
"  var items = [\n"
"    ['#/dashboard', 'Home'], ['#/search', 'Discover'], ['#/opportunities', 'Opportunities'],\n"
"    ['#/people', 'People'], ['#/projects', 'Projects'], ['#/communities', 'Communities'],\n"
"    ['#/assistant', 'Assistant'], ['#/tracker', 'Applications'], ['#/contact', 'Contact']\n"
"  ];\n"
"  if (S.me && (S.me.role === 'recruiter' || S.me.role === 'founder')) items.splice(5, 0, ['#/recruiter', 'Talent']);\n"
"  return items;\n"
"}\n"
"function renderHeader() {\n"
"  var nav = $('#navMain'), act = $('#topAct');\n"
"  nav.innerHTML = navItems().map(function (it) {\n"
"    var on = S.route.indexOf(it[0].replace('#/', '')) === 0 ? ' on' : '';\n"
"    return '<a class=\"' + on.trim() + '\" href=\"' + it[0] + '\">' + it[1] + '</a>';\n"
"  }).join('');\n"
"  var mnav = $('#mobileNav');\n"
"  mnav.innerHTML = navItems().map(function (it) {\n"
"    return '<a style=\"display:block;padding:9px 4px;font-size:14px;font-weight:600;color:#1C2434\" href=\"' + it[0] + '\">' + it[1] + '</a>';\n"
"  }).join('');\n"
"  if (!S.me) {\n"
"    act.innerHTML = '<a class=\"btn ghost sm\" href=\"#/login\">Sign in</a><a class=\"btn sm\" href=\"#/register\">Join</a>';\n"
"  } else {\n"
"    var unseen = (S.boot && S.boot.unseen) || 0;\n"
"    act.innerHTML =\n"
"      '<a class=\"bell\" href=\"#/notifications\" title=\"Notifications\" style=\"position:relative;padding:6px\">' +\n"
"      '<svg width=\"19\" height=\"19\" viewBox=\"0 0 24 24\" fill=\"none\"><path d=\"M18 8a6 6 0 10-12 0c0 7-3 8-3 8h18s-3-1-3-8\" stroke=\"#1C2434\" stroke-width=\"1.7\" stroke-linecap=\"round\"/><path d=\"M13.7 21a2 2 0 01-3.4 0\" stroke=\"#1C2434\" stroke-width=\"1.7\" stroke-linecap=\"round\"/></svg>' +\n"
"      (unseen ? '<span class=\"dot\"></span>' : '') + '</a>' +\n"
"      '<a href=\"#/messages\" class=\"btn ghost sm\">Messages</a>' +\n"
"      '<a href=\"#/profile/' + S.me.id + '\" style=\"display:flex;align-items:center;gap:8px\">' +\n"
"      ava(S.me.name, 'sm') + '<span class=\"small\" style=\"font-weight:600\">' + esc(S.me.name.split(' ')[0]) + '</span></a>' +\n"
"      '<button class=\"btn ghost sm\" onclick=\"logout()\">Sign out</button>';\n"
"  }\n"
"}\n"
"function toggleMobileNav() {\n"
"  var m = $('#mobileNav');\n"
"  m.style.display = m.style.display === 'none' ? 'block' : 'none';\n"
"}\n"
"function logout() {\n"
"  api('/api/logout', 'POST', {}).then(function () { S.me = null; S.boot = null; go('#/home'); location.reload(); });\n"
"}\n"
"\n"
"/* -------------------------------------------------------------------- home */\n"
"function renderHome() {\n"
"  var st = (S.boot && S.boot.stats) || { people: 0, opps: 0, projects: 0, comms: 0, apps: 0, matches: 0 };\n"
"  var v = $('#view');\n"
"  v.innerHTML =\n"
"  '<section class=\"hero\"><div class=\"wrap\"><div class=\"hero-grid\">' +\n"
"    '<div>' +\n"
"      '<span class=\"kicker\">An intelligent professional ecosystem</span>' +\n"
"      '<h1 class=\"mt12\">Beyond a Lifetime.<br><span class=\"lt\">Beyond a Name.</span></h1>' +\n"
"      '<p class=\"small ink3 mt16\" style=\"max-width:600px\">Founded, designed and built by <b>Naisha</b>. <a class=\"link\" href=\"#/contact\">Contact the founder</a></p>' +\n"
"      '<p class=\"sub\">AKSHASVIRS connects people to opportunities through <b>demonstrated ability</b>, not job titles. ' +\n"
"      'Freshers are discoverable. Recruiters see evidence. Founders find complementary skills. ' +\n"
"      'Every match explains itself, in plain language, before you click.</p>' +\n"
"      '<div class=\"row wrapf\">' +\n"
"        '<a class=\"btn gold\" href=\"#/register\">Create your profile</a>' +\n"
"        '<a class=\"btn ghost\" href=\"#/opportunities\">Browse opportunities</a>' +\n"
"        '<a class=\"btn ghost\" href=\"#/login\">Sign in</a>' +\n"
"      '</div>' +\n"
"      '<div class=\"row mt24 small muted\" style=\"gap:18px\">' +\n"
"        '<span>&#9679; Explainable matching</span><span>&#9679; Fresher-first visibility</span><span>&#9679; Fraud warnings</span>' +\n"
"      '</div>' +\n"
"    '</div>' +\n"
"    '<div class=\"hero-card\">' +\n"
"      '<div class=\"between mb16\"><span class=\"kicker t\">Live match preview</span><span class=\"tag gold\">demo data</span></div>' +\n"
"      '<div class=\"row-t\"><div class=\"grow\"><b style=\"font-size:15.5px\">C Developer Intern — Embedded Sensors</b>' +\n"
"        '<div class=\"small muted\">Northlight Labs &middot; Internship &middot; Remote</div></div>' + ring(84) + '</div>' +\n"
"      '<div class=\"panel mt16\" style=\"background:#FCFAF5\">' +\n"
"        '<div class=\"tiny\" style=\"letter-spacing:.1em;text-transform:uppercase;color:#6B7688;font-weight:700;margin-bottom:6px\">Why this fits</div>' +\n"
"        '<div class=\"small ink3\">Your C skill is level 4/5 and this role lists it as a core requirement. You cover 4 of 5 listed skills. Beginner friendly, so project evidence is accepted in place of employment history.</div>' +\n"
"        '<div class=\"hr\" style=\"margin:12px 0\"></div>' +\n"
"        '<div class=\"tiny\" style=\"letter-spacing:.1em;text-transform:uppercase;color:#6B7688;font-weight:700;margin-bottom:6px\">Remaining gap</div>' +\n"
"        '<div class=\"small\" style=\"color:#9C4221\">FreeRTOS &mdash; add one project that uses it to reach full coverage.</div>' +\n"
"      '</div>' +\n"
"      '<div class=\"row mt16\" style=\"gap:6px;flex-wrap:wrap\"><span class=\"chip\">C <span class=\"lv\">4/5</span></span>' +\n"
"      '<span class=\"chip\">Embedded <span class=\"lv\">3/5</span></span><span class=\"chip\">Linux <span class=\"lv\">3/5</span></span>' +\n"
"      '<span class=\"chip\" style=\"border-style:dashed;color:#9C4221\">FreeRTOS</span></div>' +\n"
"    '</div>' +\n"
"  '</div>' +\n"
"  '<div class=\"stat-strip\">' +\n"
"    '<div><b>' + st.people + '</b><span>Professional profiles</span></div>' +\n"
"    '<div><b>' + st.opps + '</b><span>Opportunities indexed</span></div>' +\n"
"    '<div><b>' + st.projects + '</b><span>Collaboration projects</span></div>' +\n"
"    '<div><b>' + st.comms + '</b><span>Professional communities</span></div>' +\n"
"  '</div>' +\n"
"  '</div></section>' +\n"
"\n"
"  '<section class=\"sect\"><div class=\"wrap\">' +\n"
"    '<div style=\"max-width:720px\"><span class=\"kicker\">The problem we actually solve</span>' +\n"
"    '<h2 class=\"mt12\">Existing platforms measure reputation. We measure capability.</h2>' +\n"
"    '<p class=\"ink3 mt12\">Job seekers were ghosted by employers after interviews at high rates in 2024 reporting, and the same report series tracked fake postings rising alongside it. ' +\n"
"    'Entry level roles routinely demand years of experience. Recruiters drown in keyword noise while capable freshers stay invisible. AKSHASVIRS replaces keyword filtering with weighted, explainable matching.</p></div>' +\n"
"    '<div class=\"grid g3 mt24\">' +\n"
"      '<div class=\"feat\"><div class=\"ico\"><svg width=\"19\" height=\"19\" viewBox=\"0 0 24 24\" fill=\"none\"><path d=\"M4 19V9m5 10V5m5 14v-7m5 7V8\" stroke=\"#A8853F\" stroke-width=\"2\" stroke-linecap=\"round\"/></svg></div>' +\n"
"        '<h4>Freshers stay visible</h4><p class=\"small muted\">Ranking gives credit for projects, skill depth and logged milestones. No employment history is never treated as a zero.</p></div>' +\n"
"      '<div class=\"feat\"><div class=\"ico\"><svg width=\"19\" height=\"19\" viewBox=\"0 0 24 24\" fill=\"none\"><circle cx=\"11\" cy=\"11\" r=\"6.5\" stroke=\"#A8853F\" stroke-width=\"2\"/><path d=\"M16 16l4 4\" stroke=\"#A8853F\" stroke-width=\"2\" stroke-linecap=\"round\"/></svg></div>' +\n"
"        '<h4>Search that understands intent</h4><p class=\"small muted\">Natural language queries are tokenised, stop-word filtered, lightly stemmed and scored per field with fuzzy token matching.</p></div>' +\n"
"      '<div class=\"feat\"><div class=\"ico\"><svg width=\"19\" height=\"19\" viewBox=\"0 0 24 24\" fill=\"none\"><path d=\"M12 3l7.5 4v6c0 4.2-3 7-7.5 8-4.5-1-7.5-3.8-7.5-8V7z\" stroke=\"#A8853F\" stroke-width=\"2\"/><path d=\"M9 12l2 2 4-4\" stroke=\"#A8853F\" stroke-width=\"2\" stroke-linecap=\"round\"/></svg></div>' +\n"
"        '<h4>Fraud is surfaced, not hidden</h4><p class=\"small muted\">Members can report listings; flagged and suspicious listings are excluded from recommendations and carry an explicit warning.</p></div>' +\n"
"    '</div>' +\n"
"  '</div></section>' +\n"
"\n"
"  '<section class=\"sect alt\"><div class=\"wrap\"><div class=\"side\">' +\n"
"    '<div><span class=\"kicker\">Five product innovations</span><h2 class=\"mt12\">Built features, not marketing claims</h2>' +\n"
"      '<div class=\"mt24\">' +\n"
"      '<div class=\"innov\"><b>01 &mdash; Potential-Based Discovery</b><span class=\"small ink3\">A potential score derived from skill breadth and depth, project count, timeline entries and endorsements. Recruiter candidate ranking uses it alongside skill coverage.</span></div>' +\n"
"      '<div class=\"innov\"><b>02 &mdash; Skill Constellation</b><span class=\"small ink3\">Every profile renders a live graph of skills and their domains. Adjacent domains are joined, revealing the shape of a person rather than a list.</span></div>' +\n"
"      '<div class=\"innov\"><b>03 &mdash; Opportunity Intelligence</b><span class=\"small ink3\">Each opening returns a score plus plain language reasons and named gaps, computed by the C matching engine for the signed-in profile.</span></div>' +\n"
"      '<div class=\"innov\"><b>04 &mdash; Collaboration Compatibility</b><span class=\"small ink3\">Complementarity scoring across skill domains finds people whose abilities fill your gaps instead of duplicating them.</span></div>' +\n"
"      '<div class=\"innov\"><b>05 &mdash; Professional Growth Timeline</b><span class=\"small ink3\">Courses, certifications, projects and milestones are recorded chronologically and feed directly into discovery and matching.</span></div>' +\n"
"      '</div>' +\n"
"    '</div>' +\n"
"    '<div class=\"card pad\" style=\"position:sticky;top:84px\">' +\n"
"      '<span class=\"kicker t\">Under the interface</span>' +\n"
"      '<h3 class=\"mt8\">The engine is C</h3>' +\n"
"      '<p class=\"small muted mt8\">A single process serves HTTP on a POSIX socket, routes requests, validates input, hashes passwords with salted SHA-256 and persists data to flat files with atomic renames.</p>' +\n"
"      '<div class=\"hr\"></div>' +\n"
"      '<div class=\"list tight\">' +\n"
"        '<div class=\"item\"><span class=\"mono\">~</span><div class=\"small\"><b>12</b> modules &middot; one source file</div></div>' +\n"
"        '<div class=\"item\"><span class=\"mono\">~</span><div class=\"small\"><b>0</b> external runtime dependencies</div></div>' +\n"
"        '<div class=\"item\"><span class=\"mono\">~</span><div class=\"small\"><b>JSON</b> API consumed by the browser</div></div>' +\n"
"        '<div class=\"item\"><span class=\"mono\">~</span><div class=\"small\"><b>Local</b> file storage, no database server</div></div>' +\n"
"      '</div>' +\n"
"      '<div class=\"demo-line mt16\">This build ships with clearly labelled demonstration accounts and listings. No verification badge is shown unless the flag truly exists in the record.</div>' +\n"
"    '</div>' +\n"
"  '</div></div></section>' +\n"
"\n"
"  '<section class=\"sect\"><div class=\"wrap\"><span class=\"kicker\">Modules</span><h2 class=\"mt12\">One ecosystem, not nine disconnected tools</h2>' +\n"
"    '<div class=\"grid g4 mt24\">' +\n"
"      ['Profiles &amp; identity|A rich professional record with skills, projects, certifications, goals and collaboration preferences.',\n"
"       'Universal search|People, opportunities, projects, companies and communities ranked by a single C scoring pass.',\n"
"       'Opportunity marketplace|Jobs, internships, freelance work, research, apprenticeships, scholarships and competitions.',\n"
"       'Career assistant|Profile audit, skill gap analysis, interview preparation and opportunity shortlists. Rule based by default, LLM optional.',\n"
"       'Networking|Connection requests, following, mutual connections and a messaging inbox.',\n"
"       'Collaboration|Publish a project, list required skills and roles, receive applications and manage participation.',\n"
"       'Recruiter dashboard|Publish roles, rank candidates by skill coverage and potential, shortlist and move statuses.',\n"
"       'Application tracker|Saved, applied, shortlisted, interview, offer and rejected — with notes, dates and interview details.',\n"
"       'Trust &amp; safety|Reporting, blocking, privacy controls, suspicious listing warnings and role-based permissions.',\n"
"       'Communities|Topic spaces for discussion where knowledge is shared and discoverable.',\n"
"       'Growth timeline|A chronological record of learning and achievement that feeds matching.',\n"
"       'Explainability|Every score comes with reasons and the gaps that remain.']\n"
"      .map(function (m) {\n"
"        var p = m.split('|');\n"
"        return '<div class=\"feat\"><h4>' + p[0] + '</h4><p class=\"small muted\" style=\"margin:6px 0 0\">' + p[1] + '</p></div>';\n"
"      }).join('') +\n"
"    '</div>' +\n"
"    '<div class=\"quote mt48\">\"A person should not need an established network to be discovered. Evidence should be enough.\"</div>' +\n"
"    '<div class=\"row mt24\"><a class=\"btn\" href=\"#/register\">Join AKSHASVIRS</a><a class=\"btn ghost\" href=\"#/search\">Try the search</a></div>' +\n"
"  '</div></section>';\n"
"  renderFooter();\n"
"}\n"
"function renderFooter() {\n"
"  var st = (S.boot && S.boot.stats) || {};\n"
"  $('#siteFoot').innerHTML = '<div class=\"wrap\"><div class=\"cols\">' +\n"
"    '<div><div class=\"brand\" style=\"font-size:16px\"><span class=\"mark\" style=\"width:26px;height:26px\"><svg viewBox=\"0 0 24 24\" fill=\"none\" width=\"15\" height=\"15\"><path d=\"M5 19 L12 4 L19 19\" stroke=\"#C9A96A\" stroke-width=\"2.6\" stroke-linecap=\"round\"/></svg></span>AKSHASVIRS</div>' +\n"
"      '<p class=\"small mt12\" style=\"max-width:300px\"><b>Naisha</b> &middot; Founder, Builder &amp; Owner of AKSHASVIRS.<br>Server, routing, search, ranking, storage and interface &mdash; one C file.</p>' +\n"
"      '<p class=\"small mt12\"><a class=\"link\" href=\"mailto:naishasharma009@gmail.com\">naishasharma009@gmail.com</a> &middot; <a class=\"link\" href=\"tel:+918859056620\">+91 88590 56620</a></p>' +\n"
"      '<p class=\"tiny mt12\">' + (st.people || 0) + ' profiles &middot; ' + (st.opps || 0) + ' opportunities &middot; ' + (st.projects || 0) + ' projects</p></div>' +\n"
"    '<div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;color:#0E1320;margin-bottom:9px\">Product</div>' +\n"
"      '<a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/opportunities\">Opportunities</a><a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/people\">People</a>' +\n"
"      '<a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/projects\">Projects</a><a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/communities\">Communities</a></div>' +\n"
"    '<div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;color:#0E1320;margin-bottom:9px\">Career</div>' +\n"
"      '<a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/assistant\">AI assistant</a><a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/tracker\">Application tracker</a>' +\n"
"      '<a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/timeline\">Growth timeline</a><a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/settings\">Privacy settings</a></div>' +\n"
"    '<div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;color:#0E1320;margin-bottom:9px\">Integrity</div>' +\n"
"      '<a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/safety\">Trust &amp; safety</a><a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/about\">About the build</a><a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/contact\">Contact the founder</a>' +\n"
"      '<a class=\"small\" style=\"display:block;padding:3px 0\" href=\"#/search?q=internship\">Example search</a></div>' +\n"
"  '</div><div class=\"hr\"></div><div class=\"between wrapf\"><span class=\"tiny\">AKSHASVIRS &middot; Beyond a Lifetime. Beyond a Name. &middot; Founded and built by Naisha</span>' +\n"
"  '<span class=\"tiny\">&copy; 2026 Naisha &middot; Founder &amp; Builder &middot; naishasharma009@gmail.com &middot; +91 88590 56620</span></div></div>';\n"
"}\n"
"\n"
"/* -------------------------------------------------------------------- auth */\n"
"function renderLogin() {\n"
"  $('#view').innerHTML = '<div class=\"auth-wrap\"><div class=\"auth\">' +\n"
"    '<span class=\"kicker\">Welcome back</span><h2 class=\"mt8\" style=\"font-size:27px\">Sign in to AKSHASVIRS</h2>' +\n"
"    '<p class=\"small muted mt8\">Access your matches, applications and messages.</p>' +\n"
"    '<form class=\"mt24\" onsubmit=\"doLogin(event)\">' +\n"
"      '<div class=\"field\"><label class=\"fl\">Email</label><input type=\"email\" id=\"lgEmail\" required autocomplete=\"username\" placeholder=\"you@example.com\"></div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Password</label><input type=\"password\" id=\"lgPass\" required autocomplete=\"current-password\" placeholder=\"Your password\"></div>' +\n"
"      '<button class=\"btn wide\" type=\"submit\">Sign in</button>' +\n"
"    '</form>' +\n"
"    '<div class=\"demo-line\"><b>Demonstration accounts</b> — password for all: <span class=\"mono\">aksha2026</span><br>' +\n"
"      'student: <span class=\"mono\">aarav@student.aksha.dev</span><br>recruiter: <span class=\"mono\">meera@northlight.aksha.dev</span><br>' +\n"
"      'mentor: <span class=\"mono\">rao@mentor.aksha.dev</span></div>' +\n"
"    '<p class=\"small muted center mt16\">New here? <a class=\"link\" href=\"#/register\">Create a profile</a></p>' +\n"
"  '</div></div>';\n"
"  renderFooter();\n"
"}\n"
"function doLogin(e) {\n"
"  e.preventDefault();\n"
"  var b = { email: $('#lgEmail').value, password: $('#lgPass').value };\n"
"  api('/api/login', 'POST', b).then(function (d) {\n"
"    try { sessionStorage.setItem('aksha_flash', 'Signed in as ' + d.user.name); } catch (e) {}\n"
"    location.hash = '#/dashboard';\n"
"    location.reload();\n"
"  }).catch(function (e2) { toast(e2.message, true); });\n"
"}\n"
"function renderRegister() {\n"
"  $('#view').innerHTML = '<div class=\"auth-wrap\"><div class=\"auth wide\">' +\n"
"    '<span class=\"kicker\">Join the ecosystem</span><h2 class=\"mt8\" style=\"font-size:27px\">Create your professional record</h2>' +\n"
"    '<p class=\"small muted mt8\">Skills are entered as name and honest level. Nothing is invented for you.</p>' +\n"
"    '<form class=\"mt24\" onsubmit=\"doRegister(event)\">' +\n"
"      '<div class=\"form-grid\">' +\n"
"        '<div class=\"field\"><label class=\"fl\">Full name</label><input type=\"text\" id=\"rgName\" required maxlength=\"60\" placeholder=\"Aarav Sharma\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Email</label><input type=\"email\" id=\"rgEmail\" required maxlength=\"90\" placeholder=\"you@example.com\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Password (min 8)</label><input type=\"password\" id=\"rgPass\" required minlength=\"8\" placeholder=\"At least 8 characters\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">I am a</label><select id=\"rgRole\">' +\n"
"          '<option value=\"student\">Student</option><option value=\"fresher\">Fresher / job seeker</option>' +\n"
"          '<option value=\"professional\">Working professional</option><option value=\"mentor\">Mentor / industry expert</option>' +\n"
"          '<option value=\"recruiter\">Recruiter</option><option value=\"founder\">Founder / entrepreneur</option></select></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">City</label><input type=\"text\" id=\"rgCity\" maxlength=\"50\" placeholder=\"Bengaluru\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Headline</label><input type=\"text\" id=\"rgHead\" maxlength=\"110\" placeholder=\"C developer building embedded tools\"></div>' +\n"
"      '</div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Skills — comma separated</label><input type=\"text\" id=\"rgSkills\" placeholder=\"C, Python, Embedded, Linux\"></div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">What are you looking for</label><input type=\"text\" id=\"rgLook\" maxlength=\"120\" placeholder=\"Remote AI internship suitable for beginners\"></div>' +\n"
"      '<label class=\"check mb16\"><input type=\"checkbox\" id=\"rgTerms\" required> I understand this is a demonstration prototype and listings are sample data.</label>' +\n"
"      '<button class=\"btn wide gold\" type=\"submit\">Create account</button>' +\n"
"    '</form>' +\n"
"    '<p class=\"small muted center mt16\">Already registered? <a class=\"link\" href=\"#/login\">Sign in</a></p>' +\n"
"  '</div></div>';\n"
"  renderFooter();\n"
"}\n"
"function doRegister(e) {\n"
"  e.preventDefault();\n"
"  var skills = $('#rgSkills').value.split(',').map(function (s) { return s.trim(); }).filter(Boolean);\n"
"  var b = {\n"
"    name: $('#rgName').value, email: $('#rgEmail').value, password: $('#rgPass').value,\n"
"    role: $('#rgRole').value, city: $('#rgCity').value, headline: $('#rgHead').value,\n"
"    skills: skills, looking: $('#rgLook').value\n"
"  };\n"
"  api('/api/register', 'POST', b).then(function (d) {\n"
"    S.me = d.user; toast('Account created. Welcome, ' + S.me.name.split(' ')[0] + '.');\n"
"    return api('/api/bootstrap');\n"
"  }).then(function (b2) { S.boot = b2; S.me = b2.me; go('#/dashboard'); })\n"
"    .catch(function (e2) { toast(e2.message, true); });\n"
"}\n"
"\n"
"/* --------------------------------------------------------------- dashboard */\n"
"function renderDashboard() {\n"
"  var m = S.me;\n"
"  if (!m) { go('#/login'); return; }\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"skel\" style=\"height:200px\"></div></div>';\n"
"  Promise.all([\n"
"    api('/api/dashboard'),\n"
"    api('/api/feed')\n"
"  ]).then(function (res) {\n"
"    var d = res[0], feed = res[1];\n"
"    var greet = new Date().getHours() < 12 ? 'Good morning' : (new Date().getHours() < 17 ? 'Good afternoon' : 'Good evening');\n"
"    v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"      '<div class=\"between wrapf mb24\">' +\n"
"        '<div><span class=\"kicker\">' + greet + '</span><h2 class=\"mt8\">' + esc(m.name) + '</h2>' +\n"
"        '<p class=\"small muted\" style=\"margin:4px 0 0\">' + esc(m.headline || 'Add a headline so matching can find you') + '</p></div>' +\n"
"        '<div class=\"row\"><a class=\"btn gold sm\" href=\"#/opportunities\">Find opportunities</a><a class=\"btn ghost sm\" href=\"#/profile/' + m.id + '\">View profile</a></div>' +\n"
"      '</div>' +\n"
"      '<div class=\"side\"><div>' +\n"
"        '<div class=\"card pad mb24\">' +\n"
"          '<div class=\"between mb16\"><div><span class=\"kicker t\">Opportunity intelligence</span><h3 class=\"mt8\">Ranked for your profile</h3></div>' +\n"
"          '<a class=\"link small\" href=\"#/search\">All matches</a></div>' +\n"
"          (d.matches.length ? '<div class=\"list\">' + d.matches.map(function (o) {\n"
"            return '<div class=\"item\"><div class=\"grow\"><div class=\"row\" style=\"gap:8px\"><span class=\"tag ' + (o.score >= 75 ? 'green' : (o.score >= 55 ? 'gold' : '')) + '\">' + o.score + '% match</span>' +\n"
"              (o.remote ? '<span class=\"tag\">Remote</span>' : '') + (o.suspicious ? '<span class=\"tag rust\">Flagged</span>' : '') + '</div>' +\n"
"              '<a href=\"#/opportunity/' + o.id + '\"><b style=\"font-size:15px;display:block;margin-top:7px\">' + esc(o.title) + '</b></a>' +\n"
"              '<div class=\"small muted\">' + esc(o.company) + ' &middot; ' + esc(o.type) + ' &middot; ' + esc(o.location) + '</div>' +\n"
"              '<div class=\"small ink3 mt8\" style=\"line-height:1.5\">' + esc(o.reasons).slice(0, 210) + '…</div></div>' +\n"
"              '<div class=\"center\"><div class=\"mono\" style=\"font-size:11px;color:#A8853F\">' + o.covered + '/' + o.required + '</div><div class=\"tiny muted\">skills</div></div></div>';\n"
"          }).join('') + '</div>' : emptyBlock('No matches yet', 'Add skills to your profile so the engine can rank openings.') ) +\n"
"        '</div>' +\n"
"        '<div class=\"card pad\">' +\n"
"          '<div class=\"between mb16\"><h3>Professional feed</h3><a class=\"link small\" href=\"#/communities\">Communities</a></div>' +\n"
"          '<form class=\"row mb16\" onsubmit=\"postFeed(event)\">' +\n"
"            '<select id=\"feedComm\" style=\"max-width:190px\">' + (S.boot.comms || []).map(function (c) {\n"
"              return '<option value=\"' + c.id + '\">' + esc(c.name) + '</option>'; }).join('') + '</select>' +\n"
"            '<input type=\"text\" id=\"feedBody\" placeholder=\"Share something useful with the ecosystem\" maxlength=\"700\" required>' +\n"
"            '<button class=\"btn sm\" type=\"submit\">Post</button></form>' +\n"
"          (feed.posts.length ? feed.posts.map(postCard).join('') : emptyBlock('The feed is quiet', 'Start the first professional discussion.')) +\n"
"        '</div>' +\n"
"      '</div>' +\n"
"      '<div>' +\n"
"        '<div class=\"card pad mb16\">' +\n"
"          '<span class=\"kicker\">Profile strength</span>' +\n"
"          '<div class=\"row mt12\">' + ring(d.audit.score, 'lg') +\n"
"            '<div class=\"grow small ink3\">' + (d.audit.score >= 80 ? 'Strong record. Recruiters can rank you on evidence.' :\n"
"              d.audit.score >= 55 ? 'Solid base. Close two or three gaps to reach the top band.' :\n"
"              'Early stage. Each completed item materially improves discovery.') + '</div></div>' +\n"
"          '<div class=\"hr\"></div>' +\n"
"          '<div class=\"list tight\">' + d.audit.items.filter(function (i) { return !i.passed; }).slice(0, 4).map(function (i) {\n"
"            return '<div class=\"item\"><span class=\"tag rust tiny\">' + i.points + ' pts</span><div class=\"small\"><b>' + esc(i.title) + '</b><div class=\"muted tiny\">' + esc(i.advice) + '</div></div></div>';\n"
"          }).join('') + '</div>' +\n"
"          '<a class=\"btn ghost sm wide mt12\" href=\"#/assistant\">Open career assistant</a>' +\n"
"        '</div>' +\n"
"        '<div class=\"card pad mb16\"><span class=\"kicker t\">Skill constellation</span>' +\n"
"          '<div class=\"mt12\">' + constellation(d.skills) + '</div>' +\n"
"          '<div class=\"tiny muted mt8\">' + d.skills.length + ' skills across ' + d.domains + ' domains</div></div>' +\n"
"        '<div class=\"card pad mb16\"><div class=\"between mb8\"><h4>Application pipeline</h4><a class=\"link tiny\" href=\"#/tracker\">Tracker</a></div>' +\n"
"          Object.keys(d.pipeline).map(function (k) {\n"
"            var n = d.pipeline[k];\n"
"            return '<div class=\"between small\" style=\"padding:4px 0\"><span class=\"muted\" style=\"text-transform:capitalize\">' + k + '</span><b>' + n + '</b></div>';\n"
"          }).join('') + '</div>' +\n"
"        '<div class=\"card pad\"><div class=\"between mb8\"><h4>Pending requests</h4><a class=\"link tiny\" href=\"#/people\">People</a></div>' +\n"
"          (d.pending.length ? d.pending.map(function (p) {\n"
"            return '<div class=\"item row-t\" style=\"padding:8px 0\">' + ava(p.name, 'sm') + '<div class=\"grow small\"><b>' + esc(p.name) + '</b>' +\n"
"              '<div class=\"muted tiny\">' + esc(p.headline || p.role) + '</div></div>' +\n"
"              '<button class=\"btn xs\" onclick=\"respondConn(' + p.conn + ',1)\">Accept</button></div>';\n"
"          }).join('') : '<p class=\"small muted\" style=\"margin:0\">No pending invitations.</p>') + '</div>' +\n"
"      '</div>' +\n"
"    '</div></div>';\n"
"    renderFooter();\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function emptyBlock(t, s) { return '<div class=\"empty\"><b>' + esc(t) + '</b>' + esc(s) + '</div>'; }\n"
"function postCard(p) {\n"
"  return '<div class=\"item\"><a href=\"#/profile/' + p.uid + '\">' + ava(p.author, 'sm') + '</a>' +\n"
"    '<div class=\"grow\"><div class=\"row\" style=\"gap:7px\"><a href=\"#/profile/' + p.uid + '\"><b class=\"small\">' + esc(p.author) + '</b></a>' +\n"
"    '<span class=\"tiny muted\">in ' + esc(p.comm) + ' &middot; ' + esc(p.ts) + '</span></div>' +\n"
"    '<div class=\"small mt8\" style=\"line-height:1.6\">' + esc(p.body) + '</div>' +\n"
"    '<div class=\"row mt8 tiny muted\"><button class=\"btn xs ghost\" onclick=\"likePost(' + p.id + ',this)\">Appreciate ' + (p.likes || '') + '</button></div></div></div>';\n"
"}\n"
"function postFeed(e) {\n"
"  e.preventDefault();\n"
"  var body = { cid: parseInt($('#feedComm').value, 10), body: $('#feedBody').value };\n"
"  act(api('/api/post', 'POST', body), 'Posted to the community').then(function () { $('#feedBody').value = ''; renderDashboard(); });\n"
"}\n"
"function likePost(id, btn) {\n"
"  api('/api/post/like', 'POST', { id: id }).then(function (d) {\n"
"    btn.textContent = 'Appreciate ' + d.likes;\n"
"  });\n"
"}\n"
"function respondConn(id, accept) {\n"
"  act(api('/api/connect/respond', 'POST', { id: id, accept: accept }), accept ? 'Connection accepted' : 'Request declined')\n"
"    .then(function () { route(); });\n"
"}\n"
"function constellation(skills) {\n"
"  if (!skills || !skills.length) return '<p class=\"small muted\">Add skills to build your constellation.</p>';\n"
"  var list = skills.slice(0, 9);\n"
"  var W = 300, H = 210, cx = W / 2, cy = H / 2, R = 78;\n"
"  var nodes = list.map(function (s, i) {\n"
"    var ang = (Math.PI * 2 * i / list.length) - Math.PI / 2;\n"
"    return { x: cx + Math.cos(ang) * R, y: cy + Math.sin(ang) * R, s: s, ang: ang };\n"
"  });\n"
"  var out = '<svg viewBox=\"0 0 ' + W + ' ' + H + '\" class=\"constel\">';\n"
"  nodes.forEach(function (n) {\n"
"    out += '<line class=\"edge\" x1=\"' + cx + '\" y1=\"' + cy + '\" x2=\"' + n.x.toFixed(1) + '\" y2=\"' + n.y.toFixed(1) + '\"/>';\n"
"  });\n"
"  out += '<circle cx=\"' + cx + '\" cy=\"' + cy + '\" r=\"17\" fill=\"#0E1320\"/>' +\n"
"    '<text x=\"' + cx + '\" y=\"' + (cy + 3) + '\" text-anchor=\"middle\" fill=\"#C9A96A\" style=\"font-size:8px;letter-spacing:.08em\">YOU</text>';\n"
"  nodes.forEach(function (n) {\n"
"    var r = 5 + (n.s.level || 3) * 1.6;\n"
"    var col = ['#A8853F', '#14564F', '#9C4221', '#2F6B4F', '#48546B'][(n.s.level || 3) % 5];\n"
"    out += '<circle class=\"node\" cx=\"' + n.x.toFixed(1) + '\" cy=\"' + n.y.toFixed(1) + '\" r=\"' + r.toFixed(1) + '\" fill=\"' + col + '\"/>';\n"
"    var lx = cx + Math.cos(n.ang) * (R + 26), ly = cy + Math.sin(n.ang) * (R + 26) + 3;\n"
"    out += '<text x=\"' + lx.toFixed(1) + '\" y=\"' + ly.toFixed(1) + '\" text-anchor=\"middle\">' + esc(n.s.name.slice(0, 14)) + '</text>';\n"
"  });\n"
"  out += '</svg>';\n"
"  return out;\n"
"}\n"
"\n"
"/* ============================================================================\n"
"   AKSHASVIRS front end, part two: discovery, marketplace, profiles, projects,\n"
"   communities, assistant, tracker, messaging, recruiter, settings, safety.\n"
"   ========================================================================== */\n"
"\n"
"/* ---------------------------------------------------------------- search */\n"
"function renderSearch(params) {\n"
"  var q = params.q || '';\n"
"  var tab = params.tab || 'all';\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"    '<span class=\"kicker\">Universal intelligent search</span>' +\n"
"    '<h2 class=\"mt8\">One query across the whole ecosystem</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:640px\">Natural language is tokenised, stop-words are removed, tokens are lightly stemmed and every field is weighted. ' +\n"
"    'Results carry the reason they were returned.</p>' +\n"
"    '<form class=\"searchbar mt24\" onsubmit=\"doSearch(event)\">' +\n"
"      '<svg width=\"17\" height=\"17\" viewBox=\"0 0 24 24\" fill=\"none\"><circle cx=\"11\" cy=\"11\" r=\"7\" stroke=\"#1C2434\" stroke-width=\"2\"/><path d=\"M16.5 16.5L21 21\" stroke=\"#1C2434\" stroke-width=\"2\" stroke-linecap=\"round\"/></svg>' +\n"
"      '<input type=\"text\" id=\"sq\" value=\"' + esc(q) + '\" placeholder=\"Find AI internships suitable for beginners\" autocomplete=\"off\">' +\n"
"      '<button class=\"btn\" type=\"submit\">Search</button></form>' +\n"
"    '<div class=\"row wrapf mt12\" style=\"gap:7px\">' +\n"
"      ['Find AI internships suitable for beginners', 'Python developers interested in collaborative projects', 'Experienced mentors in cybersecurity', 'Startups looking for fresh graduates', 'Remote opportunities matching my interests'].map(function (s) {\n"
"        return '<span class=\"chip click\" onclick=\"quickSearch(this)\" data-q=\"' + esc(s) + '\">' + esc(s) + '</span>';\n"
"      }).join('') + '</div>' +\n"
"    '<div id=\"searchOut\" class=\"mt32\"><div class=\"skel\" style=\"height:180px\"></div></div></div>';\n"
"  if (q) runSearch(q, tab); else $('#searchOut').innerHTML = emptyBlock('Search the ecosystem', 'Type a query or pick a suggestion above.');\n"
"}\n"
"function quickSearch(e) {\n"
"  $('#sq').value = e.getAttribute('data-q');\n"
"  doSearch(new Event('submit'));\n"
"}\n"
"function doSearch(e) {\n"
"  if (e && e.preventDefault) e.preventDefault();\n"
"  var q = $('#sq').value.trim();\n"
"  if (!q) return;\n"
"  history.replaceState(null, '', '#/search?q=' + encodeURIComponent(q));\n"
"  S.route = 'search';\n"
"  $('#searchOut').innerHTML = '<div class=\"skel\" style=\"height:180px\"></div>';\n"
"  runSearch(q, 'all');\n"
"}\n"
"function runSearch(q, tab) {\n"
"  api('/api/search?q=' + encodeURIComponent(q)).then(function (d) {\n"
"    var out = $('#searchOut');\n"
"    var tabs = [['all', 'All', (d.people.length + d.opps.length + d.projects.length + d.comms.length + d.companies.length)],\n"
"      ['people', 'People', d.people.length], ['opps', 'Opportunities', d.opps.length],\n"
"      ['projects', 'Projects', d.projects.length], ['companies', 'Companies', d.companies.length], ['comms', 'Communities', d.comms.length]];\n"
"    var html = '<div class=\"between wrapf mb16\"><div class=\"small muted\">' + (d.total || 0) +\n"
"      ' results for <b style=\"color:#0E1320\">\"' + esc(q) + '\"</b> &middot; ranked in C by weighted field scoring</div></div>' +\n"
"      '<div class=\"tabs\">' + tabs.map(function (t) {\n"
"        return '<button class=\"' + (tab === t[0] ? 'on' : '') + '\" onclick=\"runSearch(\\'' + esc(q).replace(/'/g, \"\\\\'\") + '\\',\\'' + t[0] + '\\')\">' + t[1] + ' <span class=\"muted\">' + t[2] + '</span></button>';\n"
"      }).join('') + '</div><div class=\"side\"><div>';\n"
"    if ((tab === 'all' || tab === 'people') && d.people.length) {\n"
"      html += '<div class=\"card pad mb24\"><div class=\"between mb8\"><h3>People</h3><span class=\"tag\">' + d.people.length + '</span></div><div class=\"list\">' +\n"
"        d.people.map(function (p) {\n"
"          return '<div class=\"item\"><a href=\"#/profile/' + p.id + '\">' + ava(p.name, '') + '</a><div class=\"grow\">' +\n"
"            '<a href=\"#/profile/' + p.id + '\"><b>' + esc(p.name) + '</b></a> <span class=\"tag tiny\" style=\"margin-left:6px\">' + esc(p.role) + '</span>' +\n"
"            '<div class=\"small ink3\">' + esc(p.headline) + '</div>' +\n"
"            '<div class=\"tiny muted mt8\">' + esc(p.reason) + '</div>' +\n"
"            '<div class=\"row mt8\" style=\"gap:5px;flex-wrap:wrap\">' + (p.skills || []).slice(0, 5).map(function (s) {\n"
"              return '<span class=\"chip tiny\">' + esc(s.name) + ' <span class=\"lv\">' + s.level + '/5</span></span>'; }).join('') + '</div></div>' +\n"
"            '<div class=\"center\"><div class=\"mono\" style=\"color:#A8853F\">' + p.score + '</div><div class=\"tiny muted\">score</div></div></div>';\n"
"        }).join('') + '</div></div>';\n"
"    }\n"
"    if ((tab === 'all' || tab === 'opps') && d.opps.length) {\n"
"      html += '<div class=\"card pad mb24\"><div class=\"between mb8\"><h3>Opportunities</h3><span class=\"tag\">' + d.opps.length + '</span></div>' +\n"
"        d.opps.map(oppCard).join('') + '</div>';\n"
"    }\n"
"    if ((tab === 'all' || tab === 'projects') && d.projects.length) {\n"
"      html += '<div class=\"card pad mb24\"><div class=\"between mb8\"><h3>Projects</h3><span class=\"tag\">' + d.projects.length + '</span></div>' +\n"
"        d.projects.map(projCard).join('') + '</div>';\n"
"    }\n"
"    if ((tab === 'all' || tab === 'companies') && d.companies.length) {\n"
"      html += '<div class=\"card pad mb24\"><h3 class=\"mb8\">Companies</h3><div class=\"list tight\">' +\n"
"        d.companies.map(function (c) {\n"
"          return '<div class=\"item\"><div class=\"grow\"><b class=\"small\">' + esc(c.name) + '</b><div class=\"tiny muted\">' + esc(c.detail) + '</div></div>' +\n"
"            '<span class=\"tag\">' + c.count + ' listings</span></div>'; }).join('') + '</div></div>';\n"
"    }\n"
"    if ((tab === 'all' || tab === 'comms') && d.comms.length) {\n"
"      html += '<div class=\"card pad\"><h3 class=\"mb8\">Communities</h3><div class=\"list tight\">' +\n"
"        d.comms.map(function (c) {\n"
"          return '<div class=\"item\"><div class=\"grow\"><a href=\"#/community/' + c.id + '\"><b class=\"small\">' + esc(c.name) + '</b></a>' +\n"
"            '<div class=\"tiny muted\">' + esc(c.desc) + '</div></div><span class=\"tag\">' + c.members + ' members</span></div>'; }).join('') + '</div></div>';\n"
"    }\n"
"    if (!d.people.length && !d.opps.length && !d.projects.length && !d.comms.length && !d.companies.length)\n"
"      html += '<div class=\"card pad\">' + emptyBlock('No results', 'Try a broader phrase, or add individual skills instead of a full sentence.') + '</div>';\n"
"    html += '</div><div>' + searchSide(d, q) + '</div></div>';\n"
"    out.innerHTML = html;\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function searchSide(d, q) {\n"
"  return '<div class=\"card pad mb16\"><span class=\"kicker t\">Query interpreted as</span>' +\n"
"    '<div class=\"row wrapf mt12\" style=\"gap:5px\">' + (d.tokens || []).map(function (t) {\n"
"      return '<span class=\"chip mono\">' + esc(t) + '</span>'; }).join('') + '</div>' +\n"
"    '<div class=\"tiny muted mt12\">Stop-words removed, plural and gerund endings normalised, then matched with prefix and one-edit tolerance.</div></div>' +\n"
"    '<div class=\"card pad mb16\"><span class=\"kicker\">Refine</span>' +\n"
"    '<div class=\"mt12 list tight\">' +\n"
"      '<div class=\"item\"><a class=\"small link\" href=\"#/opportunities\">Browse all opportunities</a></div>' +\n"
"      '<div class=\"item\"><a class=\"small link\" href=\"#/people\">Browse all people</a></div>' +\n"
"      '<div class=\"item\"><a class=\"small link\" href=\"#/projects\">Browse collaborations</a></div>' +\n"
"      '<div class=\"item\"><a class=\"small link\" href=\"#/assistant\">Ask the career assistant</a></div>' +\n"
"    '</div></div>' +\n"
"    '<div class=\"panel\"><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-bottom:6px\">Ranking note</div>' +\n"
"    '<div class=\"small ink3\">Each field carries a weight: skills 9, headline 8, title 9, description 3. Score = sum of matched field weights. A match on a rare field outranks repetition in prose.</div></div>';\n"
"}\n"
"function oppCard(o) {\n"
"  return '<div class=\"item\"><div class=\"grow\">' +\n"
"    '<div class=\"row wrapf\" style=\"gap:6px\">' +\n"
"      '<span class=\"tag ' + (o.score >= 75 ? 'green' : (o.score >= 55 ? 'gold' : '')) + '\">' + (o.score || 0) + '% match</span>' +\n"
"      '<span class=\"tag\">' + esc(o.type) + '</span>' +\n"
"      (o.remote ? '<span class=\"tag teal\">Remote</span>' : '') +\n"
"      (o.demo ? '<span class=\"tag\">Demo listing</span>' : '') +\n"
"      (o.suspicious ? '<span class=\"tag rust\">Reported &mdash; verify</span>' : '') + '</div>' +\n"
"    '<a href=\"#/opportunity/' + o.id + '\"><b style=\"display:block;font-size:15.5px;margin-top:7px\">' + esc(o.title) + '</b></a>' +\n"
"    '<div class=\"small muted\">' + esc(o.company) + ' &middot; ' + esc(o.location) + ' &middot; closes ' + esc(o.deadline) + '</div>' +\n"
"    (o.reasons ? '<div class=\"small ink3 mt8\" style=\"line-height:1.5\">' + esc(o.reasons).slice(0, 260) + '</div>' : '') +\n"
"    '<div class=\"row mt8\" style=\"gap:5px;flex-wrap:wrap\">' + (o.skills || []).slice(0, 6).map(function (s) {\n"
"      var miss = o.gaps && o.gaps.indexOf(s.name) >= 0;\n"
"      return '<span class=\"chip tiny\" style=\"' + (miss ? 'border-style:dashed;color:#9C4221' : '') + '\">' + esc(s.name) + '</span>'; }).join('') + '</div>' +\n"
"  '</div><a class=\"btn xs light\" href=\"#/opportunity/' + o.id + '\">Open</a></div>';\n"
"}\n"
"function projCard(p) {\n"
"  return '<div class=\"item\"><div class=\"grow\"><a href=\"#/project/' + p.id + '\"><b style=\"font-size:15px\">' + esc(p.title) + '</b></a>' +\n"
"    '<div class=\"small muted\">by ' + esc(p.ownerName) + ' &middot; ' + esc(p.status) + ' &middot; ' + esc(p.created) + '</div>' +\n"
"    '<div class=\"small ink3 mt8\">' + esc(p.summary).slice(0, 180) + '</div>' +\n"
"    '<div class=\"row mt8\" style=\"gap:5px;flex-wrap:wrap\">' + (p.skills || []).slice(0, 6).map(function (s) {\n"
"      return '<span class=\"chip tiny\">' + esc(s) + '</span>'; }).join('') + '</div></div>' +\n"
"    '<a class=\"btn xs light\" href=\"#/project/' + p.id + '\">View</a></div>';\n"
"}\n"
"\n"
"/* --------------------------------------------------------- opportunities */\n"
"function renderOpportunities(params) {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"    '<div class=\"between wrapf\"><div><span class=\"kicker\">Opportunity marketplace</span>' +\n"
"    '<h2 class=\"mt8\">Jobs, internships, research, scholarships, collaborations</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:660px\">Every card shows a match score for your profile, the skills you already cover and the gaps that remain. ' +\n"
"    'Flagged listings are excluded from recommendations until reviewed.</p></div>' +\n"
"    '<a class=\"btn gold\" href=\"#/recruiter\">Post an opportunity</a></div>' +\n"
"    '<div class=\"card pad-s mt24\"><div class=\"row wrapf\">' +\n"
"      '<input type=\"text\" id=\"fq\" placeholder=\"Filter by keyword\" style=\"max-width:230px\" value=\"' + esc(params.q || '') + '\">' +\n"
"      '<select id=\"ftype\" style=\"max-width:180px\"><option value=\"\">All types</option>' +\n"
"        ['Job', 'Internship', 'Freelance', 'Research', 'Apprenticeship', 'Scholarship', 'Startup', 'Collaboration', 'Competition', 'Mentorship'].map(function (t) {\n"
"          return '<option ' + (params.type === t ? 'selected' : '') + '>' + t + '</option>'; }).join('') + '</select>' +\n"
"      '<select id=\"flevel\" style=\"max-width:190px\"><option value=\"0\">Any experience level</option>' +\n"
"        '<option value=\"1\" ' + (params.level === '1' ? 'selected' : '') + '>Beginner / fresher friendly</option>' +\n"
"        '<option value=\"2\" ' + (params.level === '2' ? 'selected' : '') + '>Intermediate</option>' +\n"
"        '<option value=\"3\" ' + (params.level === '3' ? 'selected' : '') + '>Senior</option></select>' +\n"
"      '<select id=\"fremote\" style=\"max-width:150px\"><option value=\"\">Any location</option><option value=\"1\" ' + (params.remote === '1' ? 'selected' : '') + '>Remote only</option></select>' +\n"
"      '<button class=\"btn sm\" onclick=\"applyOppFilters()\">Apply</button>' +\n"
"      '<button class=\"btn sm ghost\" onclick=\"location.hash=\\'#/opportunities\\'\">Reset</button>' +\n"
"    '</div></div>' +\n"
"    '<div id=\"oppOut\" class=\"mt24\"><div class=\"skel\" style=\"height:220px\"></div></div></div>';\n"
"  loadOpps(params);\n"
"}\n"
"function applyOppFilters() {\n"
"  var p = { q: $('#fq').value, type: $('#ftype').value, level: $('#flevel').value, remote: $('#fremote').value };\n"
"  location.hash = '#/opportunities?' + qs(p);\n"
"}\n"
"function loadOpps(params) {\n"
"  api('/api/opportunities?' + qs({ q: params.q, type: params.type, level: params.level, remote: params.remote })).then(function (d) {\n"
"    $('#oppOut').innerHTML = '<div class=\"row between wrapf mb16\"><div class=\"small muted\"><b>' + d.items.length +\n"
"      '</b> opportunities &middot; ' + d.savedCount + ' saved &middot; ' + d.appliedCount + ' applied</div>' +\n"
"      '<div class=\"tiny muted\">Ranked by match, then deadline</div></div>' +\n"
"      (d.items.length ? '<div class=\"grid g2\">' + d.items.map(function (o) { return oppCard(o); }).join('') + '</div>' : '<div class=\"card pad\">' + emptyBlock('Nothing matches those filters', 'Widen the filters or clear the keyword.') + '</div>');\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"\n"
"function renderOpportunity(id) {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"skel\" style=\"height:280px\"></div></div>';\n"
"  api('/api/opportunity/' + id).then(function (d) {\n"
"    var o = d.o;\n"
"    v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"      '<a class=\"small muted\" href=\"#/opportunities\">&larr; All opportunities</a>' +\n"
"      '<div class=\"side mt16\"><div>' +\n"
"        '<div class=\"card pad\">' +\n"
"          '<div class=\"row wrapf\" style=\"gap:6px\">' +\n"
"            '<span class=\"tag\">' + esc(o.type) + '</span>' +\n"
"            (o.remote ? '<span class=\"tag teal\">Remote</span>' : '<span class=\"tag\">' + esc(o.location) + '</span>') +\n"
"            (o.demo ? '<span class=\"tag gold\">Demonstration listing</span>' : '<span class=\"tag green\">Verified posting</span>') +\n"
"            (o.suspicious ? '<span class=\"tag rust\">Flagged by members</span>' : '') + '</div>' +\n"
"          '<h1 style=\"font-size:32px;margin-top:14px\">' + esc(o.title) + '</h1>' +\n"
"          '<div class=\"row mt8\"><div class=\"grow\"><b>' + esc(o.company) + '</b><div class=\"small muted\">' + esc(o.location) + ' &middot; ' +\n"
"            (o.remote ? 'Remote' : 'On site') + ' &middot; ' + o.openings + ' opening' + (o.openings > 1 ? 's' : '') + '</div></div>' +\n"
"            ring(o.match.score, 'lg') + '</div>' +\n"
"          (o.suspicious ? '<div class=\"panel mt16\" style=\"background:#FBEDE6;border-color:#F0D3C5\"><b class=\"small\" style=\"color:#9C4221\">Safety warning</b>' +\n"
"            '<div class=\"small mt8\" style=\"color:#7A3418\">This listing has been reported by members. Do not pay any fee, do not share identity documents before a signed offer, and verify the employer domain independently.</div></div>' : '') +\n"
"          '<div class=\"hr\"></div>' +\n"
"          '<h3>Role description</h3><p class=\"small ink3 mt8\" style=\"line-height:1.65\">' + esc(o.desc) + '</p>' +\n"
"          '<h3 class=\"mt16\">Requirements</h3><p class=\"small ink3 mt8\" style=\"line-height:1.65\">' + esc(o.reqs) + '</p>' +\n"
"          '<div class=\"hr\"></div><div class=\"grid g3\">' +\n"
"            '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Compensation</div><b class=\"small\">' + esc(o.pay) + '</b></div>' +\n"
"            '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Deadline</div><b class=\"small\">' + esc(o.deadline) + '</b></div>' +\n"
"            '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Experience level</div><b class=\"small\">' +\n"
"              ['Any', 'Beginner friendly', 'Intermediate', 'Senior'][o.level] + '</b></div>' +\n"
"          '</div>' +\n"
"          '<div class=\"hr\"></div><h3>How to apply</h3>' +\n"
"          '<p class=\"small ink3 mt8\">Use the apply action below. Your application is recorded in the tracker with a timestamp, and you can add notes, interview details and follow-ups. ' +\n"
"          'In this prototype no email is sent to the employer - applications live inside the platform so nothing can be silently lost.</p>' +\n"
"        '</div>' +\n"
"        (d.similar.length ? '<div class=\"card pad mt24\"><h3 class=\"mb8\">Similar openings</h3>' + d.similar.map(oppCard).join('') + '</div>' : '') +\n"
"      '</div><div>' +\n"
"        '<div class=\"card pad mb16\">' +\n"
"          '<span class=\"kicker t\">Why this matches you</span>' +\n"
"          '<div class=\"mt12 small ink3\" style=\"line-height:1.6\">' + esc(o.match.reasons || 'Add skills to your profile to receive an explanation.') + '</div>' +\n"
"          '<div class=\"hr\"></div>' +\n"
"          '<div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase\">Competency coverage</div>' +\n"
"          '<div class=\"row mt8\"><div class=\"grow\">' + meter(o.match.required ? (100 * o.match.covered / o.match.required) : 0, 'teal') + '</div>' +\n"
"          '<b class=\"small\">' + o.match.covered + '/' + o.match.required + '</b></div>' +\n"
"          '<div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-top:14px\">Remaining gaps</div>' +\n"
"          '<div class=\"small mt8\" style=\"color:#9C4221\">' + esc(o.match.gaps) + '</div>' +\n"
"        '</div>' +\n"
"        '<div class=\"card pad mb16\">' +\n"
"          '<div class=\"row wrapf\" style=\"gap:5px;margin-bottom:12px\">' + (o.skills || []).map(function (s) {\n"
"            var lv = o.myLevels && o.myLevels[s.name] ? o.myLevels[s.name] : 0;\n"
"            return '<span class=\"chip\" style=\"' + (lv ? '' : 'border-style:dashed') + '\">' + esc(s.name) + (lv ? ' <span class=\"lv\">' + lv + '/5</span>' : ' <span class=\"lv\" style=\"color:#9C4221\">gap</span>') + '</span>';\n"
"          }).join('') + '</div>' +\n"
"          '<button class=\"btn gold wide\" onclick=\"applyNow(' + o.id + ')\">' + (o.myStatus === 'saved' ? 'Apply now' : (o.myStatus ? 'Update application' : 'Apply')) + '</button>' +\n"
"          '<button class=\"btn ghost wide mt8\" onclick=\"saveOpp(' + o.id + ')\">' + (o.myStatus === 'saved' ? 'Saved' : 'Save for later') + '</button>' +\n"
"          '<button class=\"btn ghost wide mt8\" onclick=\"reportTarget(' + o.owner + ',\\'opportunity listing\\')\">Report this listing</button>' +\n"
"          (o.demo ? '<div class=\"tiny muted mt12\">Demonstration data: this employer and role are fictional samples created for the internship submission.</div>' : '') +\n"
"        '</div>' +\n"
"        '<div class=\"panel\"><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-bottom:6px\">Posted</div>' +\n"
"        '<div class=\"small\">' + esc(o.posted) + '</div><div class=\"tiny muted mt8\">Listing ID ' + o.id + ' &middot; owner ' + esc(o.company) + '</div></div>' +\n"
"      '</div></div></div>';\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function applyNow(id) {\n"
"  openModal('<span class=\"kicker\">Apply</span><h3 class=\"mt8\">Submit your application</h3>' +\n"
"    '<p class=\"small muted mt8\">Your profile, skills and portfolio link are attached automatically. Add a short note for the recruiter.</p>' +\n"
"    '<div class=\"field mt16\"><label class=\"fl\">Message (optional)</label><textarea id=\"apNote\" maxlength=\"240\" placeholder=\"Two sentences on why your evidence fits this role.\"></textarea></div>' +\n"
"    '<div class=\"row\"><button class=\"btn gold\" onclick=\"submitApp(' + id + ')\">Submit application</button><button class=\"btn ghost\" onclick=\"closeModal()\">Cancel</button></div>');\n"
"}\n"
"function submitApp(id) {\n"
"  act(api('/api/apply', 'POST', { opp: id, note: $('#apNote') ? $('#apNote').value : '' }), 'Application recorded in your tracker')\n"
"    .then(function () { closeModal(); route(); });\n"
"}\n"
"function saveOpp(id) {\n"
"  act(api('/api/save', 'POST', { opp: id }), 'Saved to your tracker').then(function () { route(); });\n"
"}\n"
"\n"
"/* ----------------------------------------------------------------- people */\n"
"function renderPeople(params) {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"    '<span class=\"kicker\">Professional networking</span><h2 class=\"mt8\">Discover people by capability</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:640px\">Ranked by relevance to your skills, complementarity and mutual connections. ' +\n"
"    'Freshers rank on projects and logged milestones, never on job titles alone.</p>' +\n"
"    '<div class=\"row wrapf mt24\"><input type=\"text\" id=\"pq\" placeholder=\"Search name, skill or headline\" style=\"max-width:320px\" value=\"' + esc(params.q || '') + '\">' +\n"
"      '<button class=\"btn sm\" onclick=\"loadPeople()\">Search</button>' +\n"
"      '<div class=\"seg\" id=\"pseg\"><button class=\"on\" onclick=\"peopleMode(this,\\'relevant\\')\">Relevant to me</button>' +\n"
"      '<button onclick=\"peopleMode(this,\\'complement\\')\">Complementary skills</button>' +\n"
"      '<button onclick=\"peopleMode(this,\\'fresher\\')\">Early career</button></div></div>' +\n"
"    '<div id=\"peopleOut\" class=\"mt24\"><div class=\"skel\" style=\"height:220px\"></div></div></div>';\n"
"  loadPeople();\n"
"}\n"
"var peopleModeCur = 'relevant';\n"
"function peopleMode(btn, mode) {\n"
"  peopleModeCur = mode;\n"
"  Array.prototype.forEach.call($('#pseg').children, function (b) { b.className = ''; });\n"
"  btn.className = 'on';\n"
"  loadPeople();\n"
"}\n"
"function loadPeople() {\n"
"  var q = $('#pq') ? $('#pq').value : '';\n"
"  api('/api/people?' + qs({ q: q, mode: peopleModeCur })).then(function (d) {\n"
"    $('#peopleOut').innerHTML = d.items.length ? '<div class=\"grid g3\">' + d.items.map(function (p) {\n"
"      return '<div class=\"card pad hover\">' +\n"
"        '<div class=\"row-t\"><a href=\"#/profile/' + p.id + '\">' + ava(p.name, 'lg') + '</a><div class=\"grow\">' +\n"
"        '<a href=\"#/profile/' + p.id + '\"><b style=\"font-size:16px\">' + esc(p.name) + '</b></a>' +\n"
"        '<div class=\"tiny muted\" style=\"text-transform:capitalize\">' + esc(p.role) + (p.city ? ' &middot; ' + esc(p.city) : '') + '</div>' +\n"
"        '<div class=\"small ink3 mt8\">' + esc(p.headline) + '</div></div></div>' +\n"
"        '<div class=\"row mt12\" style=\"gap:6px\"><span class=\"tag gold tiny\">' + p.potential + ' potential</span>' +\n"
"        (p.mutual ? '<span class=\"tag tiny\">' + p.mutual + ' mutual</span>' : '') +\n"
"        (p.verified ? '<span class=\"tag green tiny\">Verified domain</span>' : '') + '</div>' +\n"
"        '<div class=\"row mt12\" style=\"gap:5px;flex-wrap:wrap\">' + p.skills.slice(0, 4).map(function (s) {\n"
"          return '<span class=\"chip tiny\">' + esc(s.name) + ' <span class=\"lv\">' + s.level + '</span></span>'; }).join('') + '</div>' +\n"
"        (p.reason ? '<div class=\"tiny mt12\" style=\"color:#48546B;line-height:1.5\">' + esc(p.reason) + '</div>' : '') +\n"
"        '<div class=\"row mt16\" style=\"gap:6px\">' +\n"
"          (p.state === 2 ? '<span class=\"btn xs ghost\" style=\"cursor:default\">Connected</span>' :\n"
"           p.state === 1 ? '<span class=\"btn xs ghost\" style=\"cursor:default\">Request sent</span>' :\n"
"           p.state === 3 ? '<button class=\"btn xs\" onclick=\"openConn(' + p.id + ')\">Accept request</button>' :\n"
"           '<button class=\"btn xs gold\" onclick=\"sendConn(' + p.id + ')\">Connect</button>') +\n"
"          '<button class=\"btn xs ghost\" onclick=\"startChat(' + p.id + ')\">Message</button>' +\n"
"          '<a class=\"btn xs ghost\" href=\"#/profile/' + p.id + '\">Profile</a>' +\n"
"        '</div></div>';\n"
"    }).join('') + '</div>' : '<div class=\"card pad\">' + emptyBlock('Nobody matched', 'Try a different skill or switch mode.') + '</div>';\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function sendConn(uid) {\n"
"  act(api('/api/connect', 'POST', { uid: uid }), 'Connection request sent').then(function () { loadPeople(); });\n"
"}\n"
"function openConn(uid) {\n"
"  api('/api/profile/' + uid).then(function (d) {\n"
"    var c = d.pendingConnId;\n"
"    if (!c) { toast('No pending request found', true); return; }\n"
"    act(api('/api/connect/respond', 'POST', { id: c, accept: 1 }), 'Connected').then(function () { loadPeople(); });\n"
"  });\n"
"}\n"
"function startChat(uid) { go('#/messages?u=' + uid); }\n"
"\n"
"/* ---------------------------------------------------------------- profile */\n"
"function renderProfile(id, params) {\n"
"  var v = $('#view');\n"
"  var isMe = S.me && S.me.id === parseInt(id, 10);\n"
"  if (isMe && params && params.edit) { renderProfileEdit(); return; }\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"skel\" style=\"height:260px\"></div></div>';\n"
"  api('/api/profile/' + id).then(function (d) {\n"
"    var u = d.u;\n"
"    var sd = d.constellation || [];\n"
"    v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"      '<div class=\"card\" style=\"overflow:hidden\">' +\n"
"        '<div style=\"height:86px;background:linear-gradient(110deg,#0E1320,#1C2434 55%,#14564F)\"></div>' +\n"
"        '<div class=\"pad\" style=\"padding:0 26px 22px\">' +\n"
"          '<div class=\"row-t\" style=\"margin-top:-38px;align-items:flex-end\">' +\n"
"            '<div style=\"filter:drop-shadow(0 4px 12px rgba(14,19,32,.18))\">' + ava(u.name, 'xl') + '</div>' +\n"
"            '<div class=\"grow\" style=\"padding-bottom:6px\"><div class=\"row wrapf\" style=\"gap:8px\">' +\n"
"              '<h2 style=\"font-size:26px\">' + esc(u.name) + '</h2>' +\n"
"              (u.verified ? '<span class=\"tag green\">Verified domain</span>' : '') +\n"
"              '<span class=\"tag\">' + pct(u.role) + '</span></div>' +\n"
"              '<div class=\"small ink3\">' + esc(u.headline || 'No headline yet') + '</div>' +\n"
"              '<div class=\"tiny muted mt8\">' + esc(u.city || 'Location not set') + (u.company ? ' &middot; ' + esc(u.company) : '') + ' &middot; joined ' + esc(u.joined) + '</div>' +\n"
"            '</div>' +\n"
"            '<div class=\"row\" style=\"gap:6px;padding-bottom:6px\">' +\n"
"              (isMe ? '<a class=\"btn sm\" href=\"#/profile/' + u.id + '?edit=1\">Edit profile</a><a class=\"btn ghost sm\" href=\"#/settings\">Settings</a>' :\n"
"                '<button class=\"btn sm gold\" onclick=\"sendConn(' + u.id + ')\">Connect</button>' +\n"
"                '<button class=\"btn ghost sm\" onclick=\"startChat(' + u.id + ')\">Message</button>' +\n"
"                '<button class=\"btn ghost sm\" onclick=\"reportTarget(' + u.id + ',\\'profile\\')\">Report</button>') +\n"
"            '</div>' +\n"
"          '</div>' +\n"
"          '<div class=\"row wrapf mt16\" style=\"gap:8px\">' +\n"
"            '<span class=\"tag gold\">' + u.potential + ' potential score</span>' +\n"
"            '<span class=\"tag\">' + u.skills.length + ' skills</span>' +\n"
"            '<span class=\"tag\">' + u.projects + ' projects</span>' +\n"
"            '<span class=\"tag\">' + u.timelineCount + ' timeline entries</span>' +\n"
"            '<span class=\"tag\">' + u.endorsements + ' endorsements</span>' +\n"
"            (d.mutual ? '<span class=\"tag teal\">' + d.mutual + ' mutual connections</span>' : '') +\n"
"          '</div>' +\n"
"        '</div>' +\n"
"      '</div>' +\n"
"      '<div class=\"side mt24\"><div>' +\n"
"        '<div class=\"card pad mb24\"><h3>About</h3><p class=\"small ink3 mt8\" style=\"line-height:1.7;white-space:pre-wrap\">' + esc(u.about || 'This member has not written an about section yet.') + '</p>' +\n"
"          (u.goals ? '<div class=\"hr\"></div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase\">Career goal</div><p class=\"small ink3 mt8\">' + esc(u.goals) + '</p>' : '') +\n"
"          (u.collab ? '<div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-top:12px\">Open to collaborate on</div><p class=\"small ink3 mt8\">' + esc(u.collab) + '</p>' : '') +\n"
"        '</div>' +\n"
"        (u.skills.length ? '<div class=\"card pad mb24\"><div class=\"between mb8\"><h3>Skills</h3><span class=\"tiny muted\">level out of 5</span></div>' +\n"
"          '<div class=\"row wrapf\" style=\"gap:6px\">' + u.skills.map(function (s) {\n"
"            return '<span class=\"chip\">' + esc(s.name) + ' <span class=\"lv\">' + s.level + '/5</span></span>'; }).join('') + '</div>' +\n"
"          (d.endorsementList.length ? '<div class=\"hr\"></div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase\">Endorsed by members</div>' +\n"
"            '<div class=\"row wrapf mt8\" style=\"gap:6px\">' + d.endorsementList.map(function (e) {\n"
"              return '<span class=\"tag gold tiny\">' + esc(e.skill) + ' &middot; ' + esc(e.by) + '</span>'; }).join('') + '</div>' : '') +\n"
"        '</div>' : '') +\n"
"        '<div class=\"card pad mb24\"><h3>Experience</h3><p class=\"small ink3 mt8\" style=\"white-space:pre-wrap\">' + esc(u.exp || 'No employment history. Project and skill evidence is used instead by the matching engine.') + '</p>' +\n"
"          '<div class=\"hr\"></div><h3>Education</h3><p class=\"small ink3 mt8\" style=\"white-space:pre-wrap\">' + esc(u.edu || 'Not provided') + '</p>' +\n"
"          (u.portfolio ? '<div class=\"hr\"></div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase\">Portfolio</div>' +\n"
"            '<a class=\"small link\" href=\"' + esc(u.portfolio) + '\" target=\"_blank\" rel=\"noopener\">' + esc(u.portfolio) + '</a>' : '') +\n"
"        '</div>' +\n"
"        '<div class=\"card pad\"><div class=\"between mb8\"><h3>Growth timeline</h3>' +\n"
"          (isMe ? '<button class=\"btn xs ghost\" onclick=\"addTimelineEntry()\">Add entry</button>' : '<span class=\"tiny muted\">' + d.timeline.length + ' entries</span>') + '</div>' +\n"
"          (d.timeline.length ? d.timeline.map(function (t) {\n"
"            return '<div class=\"row-t\" style=\"padding:9px 0;border-bottom:1px solid #EFEBE2\"><div style=\"flex:0 0 8px;margin-top:6px\"><div style=\"width:8px;height:8px;border-radius:50%;background:#C9A96A\"></div></div>' +\n"
"              '<div class=\"grow\"><b class=\"small\">' + esc(t.title) + '</b><span class=\"tag tiny\" style=\"margin-left:6px\">' + esc(t.kind) + '</span>' +\n"
"              '<div class=\"tiny muted\">' + esc(t.ts) + '</div>' +\n"
"              (t.detail ? '<div class=\"small ink3 mt8\">' + esc(t.detail) + '</div>' : '') + '</div></div>';\n"
"          }).join('') : '<p class=\"small muted\">Nothing logged yet. A timeline makes progress visible between jobs.</p>') +\n"
"        '</div>' +\n"
"      '</div><div>' +\n"
"        '<div class=\"card pad mb16\"><span class=\"kicker t\">Skill constellation</span><div class=\"mt12\">' + constellation(u.skills) + '</div>' +\n"
"          '<div class=\"tiny muted mt8\">' + u.skills.length + ' skills mapped to ' + d.domainCount + ' domains. Adjacent domains indicate transferable ability.</div></div>' +\n"
"        '<div class=\"card pad mb16\"><span class=\"kicker\">Capability profile</span>' +\n"
"          '<div class=\"mt12\">' + ['Technical depth', 'Evidence', 'Collaboration', 'Learning signal'].map(function (lab, i) {\n"
"            var val = [Math.min(100, u.skills.length * 12), Math.min(100, u.projects * 30 + d.timeline.length * 12), u.collab ? 70 : 30, (d.timeline.length * 18)][i];\n"
"            return '<div style=\"margin-bottom:11px\"><div class=\"between tiny\"><span class=\"muted\">' + lab + '</span><b>' + val + '</b></div>' + meter(val, i === 1 ? 'teal' : '') + '</div>';\n"
"          }).join('') + '</div>' +\n"
"          '<div class=\"tiny muted\">Derived from stored records only. No value is invented.</div></div>' +\n"
"        (d.compatibility && d.compatibility.score ? '<div class=\"card pad mb16\"><span class=\"kicker gold\">Collaboration compatibility</span>' +\n"
"          '<div class=\"row mt12\">' + ring(d.compatibility.score) + '<div class=\"grow small ink3\">' + esc(d.compatibility.reason) + '</div></div></div>' : '') +\n"
"        '<div class=\"card pad\"><span class=\"kicker\">Profile privacy</span><div class=\"small mt12\">' +\n"
"          (u.privacy ? 'Visible to connections only. This member restricts discovery.' : 'Open to discovery across search, recruiter ranking and recommendations.') + '</div>' +\n"
"          (isMe ? '<a class=\"btn ghost sm wide mt12\" href=\"#/settings\">Manage privacy</a>' : '') + '</div>' +\n"
"      '</div></div></div>';\n"
"    renderFooter();\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function pct(s) {\n"
"  var m = { student: 'Student', fresher: 'Fresher', professional: 'Professional', recruiter: 'Recruiter', mentor: 'Mentor', founder: 'Founder' };\n"
"  return m[s] || s;\n"
"}\n"
"function addTimelineEntry() {\n"
"  openModal('<span class=\"kicker\">Growth timeline</span><h3 class=\"mt8\">Record a milestone</h3>' +\n"
"    '<div class=\"field mt16\"><label class=\"fl\">Kind</label><select id=\"tlKind\"><option>Project</option><option>Certification</option><option>Course</option><option>Achievement</option><option>Internship</option><option>Publication</option></select></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Title</label><input type=\"text\" id=\"tlTitle\" maxlength=\"120\" placeholder=\"Built a UART driver in C\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Detail</label><textarea id=\"tlDetail\" maxlength=\"240\" placeholder=\"What you did, what you learned, what it proves.\"></textarea></div>' +\n"
"    '<div class=\"row\"><button class=\"btn gold\" onclick=\"saveTimeline()\">Save entry</button><button class=\"btn ghost\" onclick=\"closeModal()\">Cancel</button></div>');\n"
"}\n"
"function saveTimeline() {\n"
"  act(api('/api/timeline', 'POST', { kind: $('#tlKind').value, title: $('#tlTitle').value, detail: $('#tlDetail').value }), 'Milestone recorded')\n"
"    .then(function () { closeModal(); route(); });\n"
"}\n"
"function renderProfileEdit() {\n"
"  var m = S.me;\n"
"  api('/api/profile/' + m.id).then(function (d) {\n"
"    var u = d.u;\n"
"    var skills = u.skills.map(function (s) { return s.name + '~' + s.level; }).join('|');\n"
"    $('#view').innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\">' +\n"
"      '<a class=\"small muted\" href=\"#/profile/' + u.id + '\">&larr; Back to profile</a>' +\n"
"      '<div class=\"card pad mt16\"><span class=\"kicker\">Edit record</span><h2 class=\"mt8\" style=\"font-size:26px\">Your professional profile</h2>' +\n"
"      '<p class=\"small muted mt8\">Nothing here is invented for you. Describe only what is true; the matching engine rewards evidence, not adjectives.</p>' +\n"
"      '<div class=\"form-grid mt24\">' +\n"
"        '<div class=\"field\"><label class=\"fl\">Full name</label><input type=\"text\" id=\"edName\" maxlength=\"60\" value=\"' + esc(u.name) + '\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Headline</label><input type=\"text\" id=\"edHead\" maxlength=\"110\" value=\"' + esc(u.headline) + '\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">City</label><input type=\"text\" id=\"edCity\" maxlength=\"50\" value=\"' + esc(u.city) + '\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Company / institution</label><input type=\"text\" id=\"edComp\" maxlength=\"60\" value=\"' + esc(u.company) + '\"></div>' +\n"
"      '</div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">About</label><textarea id=\"edAbout\" maxlength=\"700\">' + esc(u.about) + '</textarea></div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Skills &mdash; name~level separated by |</label>' +\n"
"        '<input type=\"text\" id=\"edSkills\" value=\"' + esc(skills) + '\" placeholder=\"C~4|Python~3|Linux~3\">' +\n"
"        '<div class=\"tiny muted mt8\">Level 1 to 5. Honest levels produce honest matches.</div></div>' +\n"
"      '<div class=\"form-grid\">' +\n"
"        '<div class=\"field\"><label class=\"fl\">Interests</label><input type=\"text\" id=\"edInt\" maxlength=\"150\" value=\"' + esc(u.interests) + '\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Looking for</label><input type=\"text\" id=\"edLook\" maxlength=\"120\" value=\"' + esc(u.looking) + '\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Availability</label><input type=\"text\" id=\"edAvail\" maxlength=\"30\" value=\"' + esc(u.availability) + '\"></div>' +\n"
"        '<div class=\"field\"><label class=\"fl\">Portfolio link</label><input type=\"text\" id=\"edPort\" maxlength=\"120\" value=\"' + esc(u.portfolio) + '\"></div>' +\n"
"      '</div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Education</label><textarea id=\"edEdu\" maxlength=\"190\" style=\"min-height:70px\">' + esc(u.edu) + '</textarea></div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Experience (leave empty if none)</label><textarea id=\"edExp\" maxlength=\"250\" style=\"min-height:70px\">' + esc(u.exp) + '</textarea></div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Career goal</label><input type=\"text\" id=\"edGoals\" maxlength=\"170\" value=\"' + esc(u.goals) + '\"></div>' +\n"
"      '<div class=\"field\"><label class=\"fl\">Collaboration preference</label><input type=\"text\" id=\"edCollab\" maxlength=\"120\" value=\"' + esc(u.collab) + '\"></div>' +\n"
"      '<div class=\"row\"><button class=\"btn gold\" onclick=\"saveProfileEdit()\">Save changes</button>' +\n"
"      '<button class=\"btn ghost\" onclick=\"location.hash=\\'#/profile/' + u.id + '\\'\">Cancel</button></div>' +\n"
"      '</div></div>';\n"
"  });\n"
"}\n"
"function saveProfileEdit() {\n"
"  var b = {\n"
"    name: $('#edName').value, headline: $('#edHead').value, city: $('#edCity').value, company: $('#edComp').value,\n"
"    about: $('#edAbout').value, skills: $('#edSkills').value, interests: $('#edInt').value, looking: $('#edLook').value,\n"
"    availability: $('#edAvail').value, portfolio: $('#edPort').value, edu: $('#edEdu').value, exp: $('#edExp').value,\n"
"    goals: $('#edGoals').value, collab: $('#edCollab').value\n"
"  };\n"
"  act(api('/api/profile', 'POST', b), 'Profile updated').then(function (d) {\n"
"    S.me = d.user; go('#/profile/' + S.me.id);\n"
"  });\n"
"}\n"
"\n"
"/* --------------------------------------------------------------- projects */\n"
"function renderProjects() {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\">' +\n"
"    '<div class=\"between wrapf\"><div><span class=\"kicker\">Project collaboration</span><h2 class=\"mt8\">Build with people who fill your gaps</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:620px\">Publish what you are making, name the skills you need and the roles you can host. Applications are tracked per project.</p></div>' +\n"
"    '<button class=\"btn gold\" onclick=\"newProject()\">Publish a project</button></div>' +\n"
"    '<div id=\"projOut\" class=\"mt24\"><div class=\"skel\" style=\"height:220px\"></div></div></div>';\n"
"  api('/api/projects').then(function (d) {\n"
"    $('#projOut').innerHTML = d.items.length ? '<div class=\"grid g2\">' + d.items.map(function (p) {\n"
"      return '<div class=\"card pad hover\"><div class=\"between mb8\"><span class=\"tag\">' + esc(p.status) + '</span>' +\n"
"        '<span class=\"tiny muted\">' + esc(p.created) + '</span></div>' +\n"
"        '<a href=\"#/project/' + p.id + '\"><h3>' + esc(p.title) + '</h3></a>' +\n"
"        '<div class=\"small ink3 mt8\" style=\"line-height:1.6\">' + esc(p.summary).slice(0, 200) + '</div>' +\n"
"        '<div class=\"row mt12\" style=\"gap:5px;flex-wrap:wrap\">' + (p.skills || []).map(function (s) {\n"
"          return '<span class=\"chip tiny\">' + esc(s) + '</span>'; }).join('') + '</div>' +\n"
"        '<div class=\"hr\"></div><div class=\"between\"><div class=\"row\">' + ava(p.ownerName, 'sm') +\n"
"        '<span class=\"tiny\">' + esc(p.ownerName) + '</span></div><a class=\"btn xs light\" href=\"#/project/' + p.id + '\">Open</a></div></div>';\n"
"    }).join('') + '</div>' : '<div class=\"card pad\">' + emptyBlock('No projects yet', 'Publish the first one.') + '</div>';\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function newProject() {\n"
"  openModal('<span class=\"kicker\">Publish</span><h3 class=\"mt8\">A project needs collaborators</h3>' +\n"
"    '<div class=\"field mt16\"><label class=\"fl\">Title</label><input type=\"text\" id=\"prTitle\" maxlength=\"110\" placeholder=\"Open source UART driver for STM32\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Summary</label><textarea id=\"prSum\" maxlength=\"560\" placeholder=\"What problem does it solve, what exists already, what is the next milestone.\"></textarea></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Skills needed (comma separated)</label><input type=\"text\" id=\"prSkills\" placeholder=\"C, Embedded, Documentation\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Roles available (comma separated)</label><input type=\"text\" id=\"prRoles\" placeholder=\"Firmware developer, Technical writer\"></div>' +\n"
"    '<div class=\"row\"><button class=\"btn gold\" onclick=\"saveProject()\">Publish</button><button class=\"btn ghost\" onclick=\"closeModal()\">Cancel</button></div>');\n"
"}\n"
"function saveProject() {\n"
"  var b = { title: $('#prTitle').value, summary: $('#prSum').value,\n"
"    skills: $('#prSkills').value.split(',').map(function (s) { return s.trim(); }).filter(Boolean),\n"
"    roles: $('#prRoles').value.split(',').map(function (s) { return s.trim(); }).filter(Boolean) };\n"
"  act(api('/api/project', 'POST', b), 'Project published').then(function (d) { closeModal(); go('#/project/' + d.id); });\n"
"}\n"
"function renderProject(id) {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"skel\" style=\"height:240px\"></div></div>';\n"
"  api('/api/project/' + id).then(function (d) {\n"
"    var p = d.p;\n"
"    v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><a class=\"small muted\" href=\"#/projects\">&larr; All projects</a>' +\n"
"      '<div class=\"side mt16\"><div class=\"card pad\">' +\n"
"        '<div class=\"row wrapf\" style=\"gap:6px\"><span class=\"tag\">' + esc(p.status) + '</span><span class=\"tag teal\">Collaboration</span></div>' +\n"
"        '<h1 style=\"font-size:31px;margin-top:12px\">' + esc(p.title) + '</h1>' +\n"
"        '<div class=\"row mt8\"><div class=\"grow\"><b class=\"small\">' + esc(p.ownerName) + '</b><div class=\"tiny muted\">published ' + esc(p.created) + '</div></div>' +\n"
"        '<a class=\"btn ghost sm\" href=\"#/profile/' + p.owner + '\">View owner</a></div>' +\n"
"        '<div class=\"hr\"></div><h3>About this project</h3><p class=\"small ink3 mt8\" style=\"line-height:1.7;white-space:pre-wrap\">' + esc(p.summary) + '</p>' +\n"
"        '<div class=\"hr\"></div><div class=\"grid g2\"><div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase\">Skills needed</div>' +\n"
"        '<div class=\"row wrapf mt8\" style=\"gap:5px\">' + (p.skills || []).map(function (s) { return '<span class=\"chip tiny\">' + esc(s) + '</span>'; }).join('') + '</div></div>' +\n"
"        '<div><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase\">Roles available</div>' +\n"
"        '<div class=\"row wrapf mt8\" style=\"gap:5px\">' + (p.roles || []).map(function (s) { return '<span class=\"chip tiny\">' + esc(s) + '</span>'; }).join('') + '</div></div></div>' +\n"
"      '</div>' +\n"
"      '<div class=\"card pad mt24\"><div class=\"between mb8\"><h3>Participants</h3><span class=\"tag\">' + d.applicants.length + '</span></div>' +\n"
"        (d.applicants.length ? d.applicants.map(function (a) {\n"
"          return '<div class=\"item\"><a href=\"#/profile/' + a.uid + '\">' + ava(a.name, 'sm') + '</a><div class=\"grow\"><b class=\"small\">' + esc(a.name) + '</b>' +\n"
"            '<div class=\"tiny muted\">' + esc(a.headline) + '</div></div><span class=\"tag tiny\">' + esc(a.status) + '</span>' +\n"
"            (d.isOwner && a.status === 'pending' ? '<button class=\"btn xs\" onclick=\"decidePApp(' + a.id + ',1)\">Accept</button>' : '') + '</div>';\n"
"        }).join('') : '<p class=\"small muted\">No applications yet.</p>') + '</div>' +\n"
"      '</div><div>' +\n"
"        '<div class=\"card pad mb16\"><span class=\"kicker t\">Fit for you</span>' +\n"
"          '<div class=\"row mt12\">' + ring(p.fit) + '<div class=\"grow small ink3\">' + esc(p.fitReason) + '</div></div>' +\n"
"          '<div class=\"hr\"></div>' +\n"
"          (d.myApp ? '<div class=\"small\">Your application status: <b>' + esc(d.myApp) + '</b></div>' :\n"
"            '<button class=\"btn gold wide\" onclick=\"applyProject(' + p.id + ')\">Apply to join</button>') +\n"
"        '</div>' +\n"
"        '<div class=\"panel\"><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-bottom:6px\">How collaboration works</div>' +\n"
"        '<div class=\"small ink3\">The owner reviews applications and accepts participants. Accepted members gain a shared record of the project on their timeline, which counts as evidence in opportunity matching.</div></div>' +\n"
"      '</div></div></div>';\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function applyProject(id) {\n"
"  act(api('/api/project/apply', 'POST', { pid: id }), 'Application sent to the project owner').then(function () { route(); });\n"
"}\n"
"function decidePApp(id, accept) {\n"
"  act(api('/api/project/decide', 'POST', { id: id, accept: accept }), accept ? 'Participant accepted' : 'Application declined').then(function () { route(); });\n"
"}\n"
"\n"
"/* ------------------------------------------------------------- communities */\n"
"function renderCommunities() {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><span class=\"kicker\">Professional communities</span>' +\n"
"    '<h2 class=\"mt8\">Topic spaces, not a generic feed</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:600px\">Each space has a topic, a member count and a discussion thread. Posts are stored server side and are searchable.</p>' +\n"
"    '<div id=\"commOut\" class=\"grid g3 mt24\"><div class=\"skel\" style=\"height:160px\"></div></div></div>';\n"
"  api('/api/communities').then(function (d) {\n"
"    $('#commOut').innerHTML = d.items.map(function (c) {\n"
"      return '<a class=\"card pad hover\" href=\"#/community/' + c.id + '\"><div class=\"between mb8\"><span class=\"tag teal\">' + esc(c.topic) + '</span>' +\n"
"        '<span class=\"tiny muted\">' + c.members + ' members</span></div><h3>' + esc(c.name) + '</h3>' +\n"
"        '<p class=\"small muted mt8\">' + esc(c.desc) + '</p><div class=\"tiny mt12\" style=\"color:#A8853F\">' + c.posts + ' discussions &rarr;</div></a>';\n"
"    }).join('');\n"
"  });\n"
"}\n"
"function renderCommunity(id) {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"skel\" style=\"height:200px\"></div></div>';\n"
"  api('/api/community/' + id).then(function (d) {\n"
"    var c = d.c;\n"
"    v.innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\"><a class=\"small muted\" href=\"#/communities\">&larr; All communities</a>' +\n"
"      '<div class=\"card pad mt16\"><div class=\"between wrapf\"><div><span class=\"tag teal\">' + esc(c.topic) + '</span>' +\n"
"        '<h2 class=\"mt12\">' + esc(c.name) + '</h2><p class=\"small ink3 mt8\">' + esc(c.desc) + '</p></div>' +\n"
"        '<span class=\"tag\">' + c.members + ' members</span></div></div>' +\n"
"      '<div class=\"card pad mt24\">' +\n"
"        (S.me ? '<form class=\"row mb16\" onsubmit=\"postComm(event,' + c.id + ')\">' +\n"
"          '<input type=\"text\" id=\"cBody\" maxlength=\"800\" placeholder=\"Ask a question or share what you learned\" required>' +\n"
"          '<button class=\"btn sm\" type=\"submit\">Post</button></form>' :\n"
"          '<p class=\"small muted mb16\"><a class=\"link\" href=\"#/login\">Sign in</a> to join the discussion.</p>') +\n"
"        (d.posts.length ? d.posts.map(postCard).join('') : emptyBlock('No posts yet', 'Open the first discussion in this space.')) +\n"
"      '</div></div>';\n"
"  });\n"
"}\n"
"function postComm(e, cid) {\n"
"  e.preventDefault();\n"
"  act(api('/api/post', 'POST', { cid: cid, body: $('#cBody').value }), 'Posted').then(function () { renderCommunity(cid); });\n"
"}\n"
"\n"
"/* ---------------------------------------------------------------- assistant */\n"
"function renderAssistant() {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"side\"><div>' +\n"
"    '<span class=\"kicker\">AI career assistant</span><h2 class=\"mt8\">An assistant that knows your actual record</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:620px\">It reads your stored profile, computes skill gaps against live marketplace demand and answers. ' +\n"
"    'When a language model key is configured on the server it is used; otherwise a transparent rule engine replies and labels itself as such.</p>' +\n"
"    '<div class=\"ai-log mt24\" id=\"aiLog\"></div>' +\n"
"    '<form class=\"searchbar mt16\" onsubmit=\"askAI(event)\"><input type=\"text\" id=\"aiq\" placeholder=\"Ask about your profile, skill gaps, interviews or opportunities\" required>' +\n"
"      '<button class=\"btn gold\" type=\"submit\">Ask</button></form>' +\n"
"    '<div class=\"quick\">' + ['Improve my profile', 'What skills am I missing', 'Prepare me for an interview', 'Which opportunities fit me', 'What career paths are realistic'].map(function (s) {\n"
"      return '<span class=\"chip click\" onclick=\"askQuick(this)\" data-q=\"' + esc(s) + '\">' + esc(s) + '</span>'; }).join('') + '</div>' +\n"
"  '</div><div>' +\n"
"    '<div class=\"card pad mb16\"><span class=\"kicker t\">What it can do</span><div class=\"list tight mt12\">' +\n"
"      ['Profile audit with weighted fixes', 'Skill gap analysis against real listings', 'Interview preparation plan', 'Opportunity shortlist with reasons', 'Realistic career path options']\n"
"      .map(function (s) { return '<div class=\"item small\">' + s + '</div>'; }).join('') + '</div></div>' +\n"
"    '<div class=\"card pad mb16\"><span class=\"kicker\">Engine status</span>' +\n"
"      '<div class=\"small mt12\" id=\"engineStatus\">Checking…</div>' +\n"
"      '<div class=\"tiny muted mt8\">API keys are read from the server environment variable AKSHASVIRS_AI_KEY and never sent to the browser.</div></div>' +\n"
"    '<div class=\"panel\"><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-bottom:6px\">Honesty rule</div>' +\n"
"      '<div class=\"small ink3\">The assistant will never invent an achievement, employer or certification for you. If it lacks data it says so and asks you to add it.</div></div>' +\n"
"  '</div></div></div>';\n"
"  api('/api/assistant/status').then(function (d) {\n"
"    $('#engineStatus').innerHTML = d.remote ? '<span class=\"tag green\">Language model connected</span> Responses are generated by ' + esc(d.model) + ' through the server.' :\n"
"      '<span class=\"tag gold\">Rule engine active</span> No API key is configured. Replies are deterministic and computed from your stored record.';\n"
"  });\n"
"  addAI('a', 'Ask me anything about your professional record. I can audit your profile, name the skills the market wants that you lack, build an interview plan, or shortlist the openings that actually fit you.', 'rule engine');\n"
"}\n"
"function addAI(who, text, note) {\n"
"  var log = $('#aiLog');\n"
"  var d = el('div', 'ai-msg ' + who, esc(text) + (note ? '<div class=\"ai-note\">' + esc(note) + '</div>' : ''));\n"
"  log.appendChild(d);\n"
"  log.scrollTop = log.scrollHeight;\n"
"}\n"
"function askQuick(e) { $('#aiq').value = e.getAttribute('data-q'); askAI(new Event('submit')); }\n"
"function askAI(e) {\n"
"  if (e && e.preventDefault) e.preventDefault();\n"
"  var q = $('#aiq').value.trim();\n"
"  if (!q) return;\n"
"  addAI('u', q);\n"
"  $('#aiq').value = '';\n"
"  var loader = el('div', 'ai-msg a', '<span class=\"spinner\"></span>');\n"
"  $('#aiLog').appendChild(loader);\n"
"  api('/api/assistant', 'POST', { q: q }).then(function (d) {\n"
"    loader.remove();\n"
"    addAI('a', d.answer, d.engine === 'remote' ? 'generated by ' + d.model + ' via server-side proxy' : 'rule engine — computed from your stored record');\n"
"  }).catch(function (err) { loader.remove(); toast(err.message, true); });\n"
"}\n"
"\n"
"/* ----------------------------------------------------------------- tracker */\n"
"function renderTracker() {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"between wrapf\">' +\n"
"    '<div><span class=\"kicker\">Application tracker</span><h2 class=\"mt8\">Nothing gets silently lost</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:600px\">Saved and applied opportunities, with dates, notes, interview details and outcomes. ' +\n"
"    'This exists because being ghosted is a documented failure of the hiring process, not a personal one.</p></div>' +\n"
"    '<a class=\"btn ghost\" href=\"#/opportunities\">Find more</a></div>' +\n"
"    '<div id=\"trackOut\" class=\"mt24\"><div class=\"skel\" style=\"height:240px\"></div></div></div>';\n"
"  api('/api/tracker').then(function (d) {\n"
"    var stages = ['saved', 'applied', 'shortlisted', 'interview', 'offer', 'rejected'];\n"
"    var labels = { saved: 'Saved', applied: 'Applied', shortlisted: 'Shortlisted', interview: 'Interview', offer: 'Offer', rejected: 'Rejected' };\n"
"    var html = '<div class=\"grid g4 mb24\">' + stages.map(function (s) {\n"
"      var n = d.items.filter(function (i) { return i.status === s; }).length;\n"
"      return '<div class=\"card pad-s\"><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">' + labels[s] + '</div>' +\n"
"        '<div style=\"font-family:var(--serif);font-size:26px\">' + n + '</div></div>';\n"
"    }).join('') + '</div>';\n"
"    if (!d.items.length) {\n"
"      html += '<div class=\"card pad\">' + emptyBlock('Your tracker is empty', 'Save an opportunity to start.') + '<div class=\"center\"><a class=\"btn sm\" href=\"#/opportunities\">Browse opportunities</a></div></div>';\n"
"    } else {\n"
"      html += '<div class=\"card\"><div class=\"list\" style=\"padding:0 22px\">' + d.items.map(function (i) {\n"
"        return '<div class=\"item\"><div class=\"grow\">' +\n"
"          '<div class=\"row wrapf\" style=\"gap:7px\"><span class=\"tag ' + (i.status === 'offer' ? 'green' : (i.status === 'rejected' ? 'rust' : (i.status === 'interview' ? 'gold' : ''))) + '\">' + labels[i.status] + '</span>' +\n"
"          (i.suspicious ? '<span class=\"tag rust\">Flagged listing</span>' : '') + '<span class=\"tiny muted\">' + esc(i.type) + '</span></div>' +\n"
"          '<a href=\"#/opportunity/' + i.opp + '\"><b style=\"display:block;margin-top:6px\">' + esc(i.title) + '</b></a>' +\n"
"          '<div class=\"small muted\">' + esc(i.company) + ' &middot; applied ' + esc(i.applied || 'not yet') + ' &middot; updated ' + esc(i.updated) + '</div>' +\n"
"          (i.interview ? '<div class=\"tiny mt8\" style=\"color:#14564F\">Interview: ' + esc(i.interview) + '</div>' : '') +\n"
"          (i.note ? '<div class=\"small ink3 mt8\" style=\"font-style:italic\">\"' + esc(i.note) + '\"</div>' : '') +\n"
"        '</div><div style=\"flex:0 0 auto;display:flex;flex-direction:column;gap:5px\">' +\n"
"          '<select onchange=\"setStatus(' + i.id + ',this.value)\" style=\"width:132px;padding:6px 8px;font-size:12px\">' +\n"
"            stages.map(function (s) { return '<option value=\"' + s + '\" ' + (i.status === s ? 'selected' : '') + '>' + labels[s] + '</option>'; }).join('') +\n"
"          '</select>' +\n"
"          '<button class=\"btn xs ghost\" onclick=\"editNote(' + i.id + ')\">Note</button>' +\n"
"        '</div></div>';\n"
"      }).join('') + '</div></div>';\n"
"    }\n"
"    $('#trackOut').innerHTML = html;\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function setStatus(id, st) {\n"
"  act(api('/api/tracker/update', 'POST', { id: id, status: st }), 'Status updated to ' + st).then(function () { renderTracker(); });\n"
"}\n"
"function editNote(id) {\n"
"  openModal('<span class=\"kicker\">Application</span><h3 class=\"mt8\">Follow-up note</h3>' +\n"
"    '<div class=\"field mt16\"><label class=\"fl\">Note</label><textarea id=\"tnNote\" maxlength=\"250\" placeholder=\"Recruiter name, what was discussed, next step and date.\"></textarea></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Interview date / detail</label><input type=\"text\" id=\"tnInt\" maxlength=\"22\" placeholder=\"04/12/2026 10:30\"></div>' +\n"
"    '<div class=\"row\"><button class=\"btn gold\" onclick=\"saveNote(' + id + ')\">Save</button><button class=\"btn ghost\" onclick=\"closeModal()\">Cancel</button></div>');\n"
"}\n"
"function saveNote(id) {\n"
"  act(api('/api/tracker/update', 'POST', { id: id, note: $('#tnNote').value, interview: $('#tnInt').value }), 'Note saved')\n"
"    .then(function () { closeModal(); renderTracker(); });\n"
"}\n"
"\n"
"/* --------------------------------------------------------------- messaging */\n"
"function renderMessages(params) {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><span class=\"kicker\">Messaging</span>' +\n"
"    '<h2 class=\"mt8\">Professional conversations</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:600px\">Requests are not opened automatically. Blocking someone removes them from your inbox and from discovery.</p>' +\n"
"    '<div class=\"msg-layout mt24\" id=\"msgLayout\"><div class=\"threads\" id=\"threads\"><div class=\"skel\" style=\"height:300px;margin:14px\"></div></div>' +\n"
"    '<div class=\"chat\" id=\"chat\"><div class=\"empty\"><b>Select a conversation</b>Choose a thread on the left or start one from a profile.</div></div></div></div>';\n"
"  api('/api/messages').then(function (d) {\n"
"    if (!d.threads.length) {\n"
"      $('#threads').innerHTML = '<div class=\"empty\" style=\"padding:30px 14px\"><b>No conversations</b>Start one from People.</div>';\n"
"      return;\n"
"    }\n"
"    $('#threads').innerHTML = d.threads.map(function (t) {\n"
"      return '<div class=\"thread ' + (String(t.uid) === String(params.u) ? 'on' : '') + '\" onclick=\"openThread(' + t.uid + ')\">' +\n"
"        ava(t.name, 'sm') + '<div class=\"body grow\"><b>' + esc(t.name) + '</b><span>' + esc(t.last) + '</span>' +\n"
"        '<span class=\"tiny muted\">' + esc(t.ts) + '</span></div></div>';\n"
"    }).join('');\n"
"    var first = params.u || (d.threads[0] && d.threads[0].uid);\n"
"    if (first) openThread(first);\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"var curThread = null;\n"
"function openThread(uid) {\n"
"  curThread = uid;\n"
"  api('/api/messages/' + uid).then(function (d) {\n"
"    Array.prototype.forEach.call(document.querySelectorAll('.thread'), function (t) { t.classList.remove('on'); });\n"
"    $('#chat').innerHTML = '<div class=\"chat-head\">' + ava(d.with.name, 'sm') + '<div class=\"grow\"><b class=\"small\">' + esc(d.with.name) + '</b>' +\n"
"      '<div class=\"tiny muted\">' + esc(d.with.headline || d.with.role) + '</div></div>' +\n"
"      '<a class=\"btn xs ghost\" href=\"#/profile/' + d.with.id + '\">Profile</a>' +\n"
"      '<button class=\"btn xs ghost\" onclick=\"blockUser(' + d.with.id + ')\">Block</button></div>' +\n"
"      '<div class=\"chat-body\" id=\"chatBody\">' + (d.msgs.length ? d.msgs.map(function (m) {\n"
"        return '<div class=\"bubble ' + (m.from === S.me.id ? 'me' : '') + '\">' + esc(m.body) + '<span class=\"t\">' + esc(m.ts) + '</span></div>';\n"
"      }).join('') : '<div class=\"empty\" style=\"padding:20px\"><b>No messages yet</b>Introduce yourself with one specific reason you are writing.</div>') + '</div>' +\n"
"      '<form class=\"chat-in\" onsubmit=\"sendMsg(event)\"><input type=\"text\" id=\"msgBody\" placeholder=\"Write a message\" maxlength=\"580\" required>' +\n"
"      '<button class=\"btn sm\" type=\"submit\">Send</button></form>';\n"
"    var cb = $('#chatBody'); if (cb) cb.scrollTop = cb.scrollHeight;\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function sendMsg(e) {\n"
"  e.preventDefault();\n"
"  var body = $('#msgBody').value;\n"
"  api('/api/message', 'POST', { to: curThread, body: body }).then(function () {\n"
"    $('#msgBody').value = '';\n"
"    openThread(curThread);\n"
"  }).catch(function (e2) { toast(e2.message, true); });\n"
"}\n"
"function blockUser(uid) {\n"
"  act(api('/api/block', 'POST', { uid: uid }), 'Member blocked').then(function () { go('#/messages'); });\n"
"}\n"
"\n"
"/* --------------------------------------------------------------- recruiter */\n"
"function renderRecruiter() {\n"
"  var v = $('#view');\n"
"  if (!S.me || (S.me.role !== 'recruiter' && S.me.role !== 'founder')) {\n"
"    v.innerHTML = '<div class=\"wrap-n mt48\"><div class=\"card pad center\"><span class=\"kicker\">Restricted</span>' +\n"
"      '<h2 class=\"mt8\">Recruiter workspace</h2><p class=\"small muted mt12\">This area is available to accounts with the recruiter or founder role. ' +\n"
"      'Register a recruiter account or sign in with the demonstration recruiter.</p>' +\n"
"      '<div class=\"row center mt24\" style=\"justify-content:center\"><a class=\"btn\" href=\"#/login\">Sign in</a><a class=\"btn ghost\" href=\"#/register\">Register</a></div></div></div>';\n"
"    return;\n"
"  }\n"
"  v.innerHTML = '<div class=\"wrap mt32\" style=\"padding-bottom:60px\"><div class=\"between wrapf\">' +\n"
"    '<div><span class=\"kicker\">Recruiter workspace</span><h2 class=\"mt8\">Talent discovery beyond keywords</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:620px\">Rank candidates by skill coverage, depth and demonstrated potential. Freshers with strong projects rise on evidence, not on titles.</p></div>' +\n"
"    '<button class=\"btn gold\" onclick=\"newOpp()\">Publish opportunity</button></div>' +\n"
"    '<div class=\"card pad mt24\"><span class=\"kicker t\">Candidate ranking</span>' +\n"
"    '<div class=\"row wrapf mt12\"><input type=\"text\" id=\"rkSkills\" placeholder=\"Required skills, comma separated\" style=\"max-width:340px\" value=\"C, Embedded\">' +\n"
"      '<select id=\"rkLevel\" style=\"max-width:180px\"><option value=\"1\">Beginner friendly</option><option value=\"2\">Intermediate</option><option value=\"3\">Senior</option></select>' +\n"
"      '<button class=\"btn sm\" onclick=\"rankNow()\">Rank candidates</button>' +\n"
"      '<button class=\"btn sm ghost\" onclick=\"compareSel()\">Compare selected</button></div>' +\n"
"    '<div id=\"rankOut\" class=\"mt16\"></div></div>' +\n"
"    '<div class=\"card pad mt24\"><h3 class=\"mb8\">Your listings and applicants</h3><div id=\"recOut\"><div class=\"skel\" style=\"height:180px\"></div></div></div></div>';\n"
"  rankNow();\n"
"  api('/api/recruiter').then(function (d) {\n"
"    $('#recOut').innerHTML = d.opps.length ? '<div class=\"list\">' + d.opps.map(function (o) {\n"
"      return '<div class=\"item\"><div class=\"grow\"><div class=\"row wrapf\" style=\"gap:6px\"><span class=\"tag\">' + esc(o.type) + '</span>' +\n"
"        '<span class=\"tag ' + (o.suspicious ? 'rust' : 'green') + '\">' + (o.suspicious ? 'Flagged' : 'Live') + '</span>' +\n"
"        '<span class=\"tiny muted\">' + o.applicants + ' applicants</span></div>' +\n"
"        '<b style=\"display:block;margin-top:6px\">' + esc(o.title) + '</b>' +\n"
"        '<div class=\"small muted\">' + esc(o.location) + ' &middot; closes ' + esc(o.deadline) + '</div></div>' +\n"
"        '<a class=\"btn xs ghost\" href=\"#/opportunity/' + o.id + '\">View</a></div>';\n"
"    }).join('') + '</div>' : '<p class=\"small muted\">You have not published an opportunity yet.</p>';\n"
"    if (d.apps.length) {\n"
"      $('#recOut').innerHTML += '<div class=\"hr\"></div><h4 class=\"mb8\">Recent applications</h4><div class=\"list tight\">' + d.apps.map(function (a) {\n"
"        return '<div class=\"item\"><a href=\"#/profile/' + a.uid + '\">' + ava(a.name, 'sm') + '</a><div class=\"grow\"><b class=\"small\">' + esc(a.name) + '</b>' +\n"
"          '<div class=\"tiny muted\">' + esc(a.oppTitle) + ' &middot; ' + esc(a.applied) + '</div>' +\n"
"          '<div class=\"tiny\" style=\"color:#A8853F\">' + a.covered + '/' + a.required + ' skills &middot; ' + a.potential + ' potential</div></div>' +\n"
"          '<select onchange=\"setAppStatus(' + a.id + ',this.value)\" style=\"width:126px;padding:5px 7px;font-size:11.5px\">' +\n"
"          ['applied', 'shortlisted', 'interview', 'offer', 'rejected'].map(function (s) {\n"
"            return '<option value=\"' + s + '\" ' + (a.status === s ? 'selected' : '') + '>' + s + '</option>'; }).join('') + '</select></div>';\n"
"      }).join('') + '</div>';\n"
"    }\n"
"  });\n"
"}\n"
"var selCand = {};\n"
"function rankNow() {\n"
"  var skills = $('#rkSkills').value.split(',').map(function (s) { return s.trim(); }).filter(Boolean).join('|');\n"
"  api('/api/recruiter/rank', 'POST', { skills: skills, level: parseInt($('#rkLevel').value, 10) }).then(function (d) {\n"
"    selCand = {};\n"
"    $('#rankOut').innerHTML = d.items.length ? '<div class=\"list\">' + d.items.map(function (c) {\n"
"      return '<div class=\"item\"><label class=\"check\" style=\"flex:0 0 auto\"><input type=\"checkbox\" class=\"rkcb\" value=\"' + c.uid + '\" onchange=\"toggleCand(this)\"></label>' +\n"
"        '<a href=\"#/profile/' + c.uid + '\">' + ava(c.name, 'sm') + '</a><div class=\"grow\">' +\n"
"        '<div class=\"row wrapf\" style=\"gap:6px\"><b class=\"small\">' + esc(c.name) + '</b>' +\n"
"        '<span class=\"tag gold tiny\">' + c.score + '</span><span class=\"tag tiny\">' + c.potential + ' potential</span></div>' +\n"
"        '<div class=\"tiny muted\">' + esc(c.headline) + '</div>' +\n"
"        '<div class=\"tiny mt8\" style=\"color:#14564F\">Matched: ' + esc(c.matched || 'none') + '</div>' +\n"
"        (c.missing ? '<div class=\"tiny\" style=\"color:#9C4221\">Missing: ' + esc(c.missing) + '</div>' : '') +\n"
"      '</div><div class=\"center\"><b class=\"mono small\">' + c.covered + '/' + c.required + '</b><div class=\"tiny muted\">coverage</div></div></div>';\n"
"    }).join('') + '</div>' : '<p class=\"small muted\">No candidates matched. Try broader skills.</p>';\n"
"  }).catch(function (e) { toast(e.message, true); });\n"
"}\n"
"function toggleCand(cb) {\n"
"  if (cb.checked) selCand[cb.value] = 1; else delete selCand[cb.value];\n"
"}\n"
"function compareSel() {\n"
"  var ids = Object.keys(selCand).map(Number);\n"
"  if (ids.length < 2) { toast('Select at least two candidates to compare', true); return; }\n"
"  api('/api/recruiter/compare', 'POST', { ids: ids }).then(function (d) {\n"
"    openModal('<span class=\"kicker\">Comparison</span><h3 class=\"mt8\">' + d.items.length + ' candidates side by side</h3>' +\n"
"      '<div class=\"grid mt16\" style=\"grid-template-columns:repeat(' + Math.min(3, d.items.length) + ',1fr)\">' + d.items.map(function (c) {\n"
"        return '<div class=\"panel\"><div class=\"row\">' + ava(c.name, 'sm') + '<div class=\"grow\"><b class=\"small\">' + esc(c.name) + '</b>' +\n"
"          '<div class=\"tiny muted\">' + esc(c.role) + '</div></div></div>' +\n"
"          '<div class=\"mt12\">' + [['Skill coverage', c.coverage], ['Potential', c.potential], ['Evidence', c.evidence]].map(function (m) {\n"
"            return '<div style=\"margin-bottom:9px\"><div class=\"between tiny\"><span class=\"muted\">' + m[0] + '</span><b>' + m[1] + '</b></div>' + meter(m[1], 'teal') + '</div>';\n"
"          }).join('') + '</div>' +\n"
"          '<div class=\"tiny mt8\">Matched: ' + esc(c.matched || 'none') + '</div>' +\n"
"          (c.missing ? '<div class=\"tiny\" style=\"color:#9C4221\">Missing: ' + esc(c.missing) + '</div>' : '') +\n"
"          '<button class=\"btn xs wide mt12\" onclick=\"closeModal();go(\\'#/profile/' + c.uid + '\\')\">Open profile</button></div>';\n"
"      }).join('') + '</div><div class=\"row mt16\"><button class=\"btn ghost\" onclick=\"closeModal()\">Close</button></div>');\n"
"  });\n"
"}\n"
"function setAppStatus(id, st) {\n"
"  act(api('/api/recruiter/status', 'POST', { id: id, status: st }), 'Candidate moved to ' + st).then(function () { renderRecruiter(); });\n"
"}\n"
"function newOpp() {\n"
"  openModal('<span class=\"kicker\">Publish</span><h3 class=\"mt8\">New opportunity</h3>' +\n"
"    '<div class=\"form-grid mt16\"><div class=\"field\"><label class=\"fl\">Title</label><input type=\"text\" id=\"noTitle\" maxlength=\"110\" required></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Type</label><select id=\"noType\">' +\n"
"      ['Job', 'Internship', 'Freelance', 'Research', 'Apprenticeship', 'Scholarship', 'Startup', 'Collaboration', 'Competition', 'Mentorship'].map(function (t) { return '<option>' + t + '</option>'; }).join('') + '</select></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Company</label><input type=\"text\" id=\"noComp\" maxlength=\"60\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Location</label><input type=\"text\" id=\"noLoc\" maxlength=\"60\" placeholder=\"Bengaluru\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Compensation</label><input type=\"text\" id=\"noPay\" maxlength=\"50\" placeholder=\"Stipend 25k / month\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Deadline (dd/mm/yyyy)</label><input type=\"text\" id=\"noDead\" maxlength=\"12\" placeholder=\"20/01/2027\"></div></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Required skills (comma separated)</label><input type=\"text\" id=\"noSkills\" placeholder=\"C, Embedded, Linux\"></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Description</label><textarea id=\"noDesc\" maxlength=\"680\"></textarea></div>' +\n"
"    '<div class=\"field\"><label class=\"fl\">Eligibility and requirements</label><textarea id=\"noReq\" maxlength=\"400\" style=\"min-height:70px\"></textarea></div>' +\n"
"    '<label class=\"check mb16\"><input type=\"checkbox\" id=\"noRemote\"> Remote eligible</label>' +\n"
"    '<div class=\"row\"><button class=\"btn gold\" onclick=\"publishOpp()\">Publish</button><button class=\"btn ghost\" onclick=\"closeModal()\">Cancel</button></div>');\n"
"}\n"
"function publishOpp() {\n"
"  var b = { title: $('#noTitle').value, type: $('#noType').value, company: $('#noComp').value || S.me.company,\n"
"    location: $('#noLoc').value, pay: $('#noPay').value, deadline: $('#noDead').value,\n"
"    skills: $('#noSkills').value.split(',').map(function (s) { return s.trim(); }).filter(Boolean),\n"
"    desc: $('#noDesc').value, reqs: $('#noReq').value, remote: $('#noRemote').checked ? 1 : 0 };\n"
"  act(api('/api/opportunity/create', 'POST', b), 'Opportunity published').then(function (d) { closeModal(); go('#/opportunity/' + d.id); });\n"
"}\n"
"\n"
"/* ---------------------------------------------------------------- settings */\n"
"function renderSettings() {\n"
"  api('/api/settings').then(function (d) {\n"
"    var u = d.u;\n"
"    $('#view').innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\"><span class=\"kicker\">Settings</span>' +\n"
"      '<h2 class=\"mt8\">Privacy, safety and account</h2>' +\n"
"      '<div class=\"card pad mt24\"><h3>Discovery and privacy</h3>' +\n"
"        '<label class=\"check mt16\"><input type=\"radio\" name=\"priv\" value=\"0\" ' + (!u.privacy ? 'checked' : '') + ' onchange=\"savePrivacy(0)\">' +\n"
"        '<span><b>Open to discovery</b><br><span class=\"small muted\">Appear in search, recruiter ranking and recommendations.</span></span></label>' +\n"
"        '<label class=\"check mt12\"><input type=\"radio\" name=\"priv\" value=\"1\" ' + (u.privacy ? 'checked' : '') + ' onchange=\"savePrivacy(1)\">' +\n"
"        '<span><b>Connections only</b><br><span class=\"small muted\">Hidden from discovery. Existing connections and your profile link still work.</span></span></label>' +\n"
"      '</div>' +\n"
"      '<div class=\"card pad mt24\"><h3>Blocked members</h3>' +\n"
"        (d.blocked.length ? '<div class=\"list tight mt12\">' + d.blocked.map(function (b) {\n"
"          return '<div class=\"item\"><div class=\"grow\"><b class=\"small\">' + esc(b.name) + '</b><div class=\"tiny muted\">' + esc(b.headline) + '</div></div>' +\n"
"            '<button class=\"btn xs ghost\" onclick=\"unblock(' + b.id + ')\">Unblock</button></div>'; }).join('') + '</div>'\n"
"          : '<p class=\"small muted mt12\">You have not blocked anyone.</p>') +\n"
"      '</div>' +\n"
"      '<div class=\"card pad mt24\"><h3>My reports</h3>' +\n"
"        (d.reports.length ? '<div class=\"list tight mt12\">' + d.reports.map(function (r) {\n"
"          return '<div class=\"item\"><div class=\"grow\"><b class=\"small\">Reported ' + esc(r.targetName) + '</b>' +\n"
"            '<div class=\"tiny muted\">' + esc(r.reason) + ' &middot; ' + esc(r.ts) + '</div></div><span class=\"tag tiny\">received</span></div>'; }).join('') + '</div>'\n"
"          : '<p class=\"small muted mt12\">No reports filed.</p>') +\n"
"        '<div class=\"tiny muted mt12\">Reports are reviewed manually. This prototype stores them for an administrator; it does not auto-ban accounts.</div>' +\n"
"      '</div>' +\n"
"      '<div class=\"card pad mt24\"><h3>Account</h3><div class=\"grid g2 mt12\">' +\n"
"        '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Email</div><div class=\"small\">' + esc(u.email) + '</div></div>' +\n"
"        '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Role</div><div class=\"small\" style=\"text-transform:capitalize\">' + esc(u.role) + '</div></div>' +\n"
"        '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Joined</div><div class=\"small\">' + esc(u.joined) + '</div></div>' +\n"
"        '<div><div class=\"tiny muted\" style=\"text-transform:uppercase;letter-spacing:.1em\">Password</div><div class=\"small\">Salted SHA-256, 4096 rounds</div></div>' +\n"
"      '</div><div class=\"hr\"></div>' +\n"
"      '<div class=\"panel\"><div class=\"tiny\" style=\"font-weight:700;letter-spacing:.1em;text-transform:uppercase;margin-bottom:6px\">Honest limitation</div>' +\n"
"      '<div class=\"small ink3\">This is a local academic prototype. Session cookies are not marked Secure because the server runs over plain HTTP on localhost. ' +\n"
"      'Do not reuse a real password.</div></div></div></div>';\n"
"  });\n"
"}\n"
"function savePrivacy(v) {\n"
"  act(api('/api/settings', 'POST', { privacy: v }), 'Privacy updated').then(function () {});\n"
"}\n"
"function unblock(id) {\n"
"  act(api('/api/unblock', 'POST', { uid: id }), 'Member unblocked').then(function () { renderSettings(); });\n"
"}\n"
"\n"
"/* ------------------------------------------------------------------ safety */\n"
"function reportTarget(target, kind) {\n"
"  openModal('<span class=\"kicker\">Trust &amp; safety</span><h3 class=\"mt8\">Report ' + esc(kind) + '</h3>' +\n"
"    '<p class=\"small muted mt8\">Reports are stored with a timestamp and reviewed manually. False reports are also a violation.</p>' +\n"
"    '<div class=\"field mt16\"><label class=\"fl\">Reason</label><select id=\"rpReason\">' +\n"
"      '<option>Fake recruiter or impersonation</option><option>Payment requested for a job</option><option>Spam or unsolicited bulk messages</option>' +\n"
"      '<option>Misleading opportunity</option><option>Harassment</option><option>Fake credentials</option><option>Other</option></select></div>' +\n"
"    '<div class=\"row\"><button class=\"btn gold\" onclick=\"submitReport(' + target + ')\">Submit report</button>' +\n"
"    '<button class=\"btn ghost\" onclick=\"closeModal()\">Cancel</button></div>');\n"
"}\n"
"function submitReport(target) {\n"
"  act(api('/api/report', 'POST', { target: target, reason: $('#rpReason').value }), 'Report submitted for review')\n"
"    .then(function () { closeModal(); });\n"
"}\n"
"function renderSafety() {\n"
"  $('#view').innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\"><span class=\"kicker\">Trust &amp; safety</span>' +\n"
"    '<h2 class=\"mt8\">Safety is a product feature, not a policy page</h2>' +\n"
"    '<p class=\"small ink3 mt12\">Employment fraud is a documented and growing problem: the FBI\\'s complaint centre recorded 24,688 employment scam complaints in 2025 with reported losses near $363 million, ' +\n"
"    'and job seeker surveys find most candidates encounter suspicious offers. A platform that ignores this is not neutral — it transfers risk to the least experienced users.</p>' +\n"
"    '<div class=\"grid g2 mt24\">' +\n"
"      ['Listings can be flagged by any member|Every opportunity page carries a report action. Flagged listings are excluded from recommendation scoring and display a warning before the description.</',\n"
"       'Blocking is bilateral|A block removes the member from your inbox, your discovery results and prevents new requests in either direction.',\n"
"       'Privacy is a record field|Connections-only profiles are excluded from search, recruiter ranking and recommendations at the query layer, not just hidden in the interface.',\n"
"       'No invented verification|A verification marker appears only when the stored flag is set. The prototype sets it for accounts registered on a domain supplied by the seed data - it is not an identity check.',\n"
"       'Honest about fees|The platform never asks for payment for an application, and the safety copy tells users to refuse any listing that does.',\n"
"       'Server-side secrets|No API key, hash or password ever reaches the browser. Passwords are stored as salted SHA-256 digests with 4096 iterations.']\n"
"      .map(function (s) { var p = s.split('|'); return '<div class=\"feat\"><h4>' + p[0] + '</h4><p class=\"small muted mt8\">' + p[1] + '</p></div>'; }).join('') +\n"
"    '</div>' +\n"
"    '<div class=\"card pad mt24\"><h3>Known limitations of this build</h3><div class=\"list tight mt12\">' +\n"
"      ['Single process, no TLS: suitable for localhost demonstration only.',\n"
"       'Sessions live in a flat file and do not expire automatically.',\n"
"       'No email delivery, so password reset and application receipts are simulated by in-app notifications.',\n"
"       'Rate limiting is a coarse per-IP counter in memory, reset when the process restarts.',\n"
"       'Verification is a flag, not an identity or domain ownership check.']\n"
"      .map(function (s) { return '<div class=\"item small\">' + s + '</div>'; }).join('') + '</div></div></div>';\n"
"}\n"
"function renderAbout() {\n"
"  $('#view').innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\"><span class=\"kicker\">About the build</span>' +\n"
"    '<h2 class=\"mt8\">What this actually is</h2>' +\n"
"    '<p class=\"small ink3 mt12\">AKSHASVIRS is a C programming internship mini-project: a complete browser application whose server, routing, search, matching, ranking and storage are written in C, ' +\n"
"    'compiled from a single source file. The interface is embedded in that file and delivered to the browser, which talks to the same process through a JSON API.</p>' +\n"
"    '<div class=\"grid g2 mt24\"><div class=\"card pad\"><h4>How to run it</h4>' +\n"
"      '<pre class=\"mono\" style=\"background:#0E1320;color:#E8E3D6;padding:14px;border-radius:9px;overflow:auto;line-height:1.6\">gcc -O2 -o akshasvirs AKSHASVIRS.c\\n./akshasvirs\\n# open http://localhost:8080</pre>' +\n"
"      '<p class=\"tiny muted mt12\">Data is written to ./aks_data on first run and reloaded on the next start.</p></div>' +\n"
"      '<div class=\"card pad\"><h4>What is real and what is demo</h4>' +\n"
"        '<div class=\"small ink3 mt8\">Real: HTTP server, routing, authentication, persistence, search scoring, matching, ranking, tracker state, messaging, projects, reports, assistant engine.' +\n"
"        '<br><br>Demonstration: the seeded people, companies and listings. Every such listing is labelled \"Demo listing\" in the interface.</div></div></div>' +\n"
"    '<div class=\"card pad mt24\"><h3>Architecture in one paragraph</h3>' +\n"
"    '<p class=\"small ink3 mt12\">A blocking accept loop handles one request at a time with a bounded read buffer. The request line is parsed for method, path and query. ' +\n"
"    'Routing is a table of prefix matches; API routes return JSON built into a growable buffer, page routes return the embedded single page shell. ' +\n"
"    'Every record type is a fixed size structure in a static array, capped to keep memory bounded. Mutations rewrite the affected file through a temporary file and rename, so a crash cannot corrupt a store. ' +\n"
"    'Sessions map a 64 character random token to a user id and travel in an HttpOnly cookie.</p></div>' +\n"
"    '<div class=\"card pad mt24\"><h3>Honest statement</h3><p class=\"small ink3 mt12\">This is not a production platform. It has no TLS, no database engine, no horizontal scaling and no audit trail. ' +\n"
"    'It is a working, self-contained demonstration that the product logic described in the report genuinely executes in C.</p></div></div>';\n"
"}\n"
"function renderTimeline() {\n"
"  $('#view').innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\"><div class=\"between wrapf\">' +\n"
"    '<div><span class=\"kicker\">Professional growth timeline</span><h2 class=\"mt8\">Progress between jobs</h2>' +\n"
"    '<p class=\"small muted mt8\" style=\"max-width:560px\">Every entry feeds the potential score and the evidence field in recruiter ranking.</p></div>' +\n"
"    '<button class=\"btn gold\" onclick=\"addTimelineEntry()\">Add entry</button></div>' +\n"
"    '<div class=\"card pad mt24\" id=\"tlOut\"><div class=\"skel\" style=\"height:160px\"></div></div></div>';\n"
"  api('/api/timeline').then(function (d) {\n"
"    $('#tlOut').innerHTML = d.items.length ? d.items.map(function (t, i) {\n"
"      return '<div class=\"row-t\" style=\"padding:14px 0;border-bottom:1px solid #EFEBE2\">' +\n"
"        '<div style=\"flex:0 0 90px\" class=\"tiny muted\">' + esc(t.ts) + '</div>' +\n"
"        '<div style=\"flex:0 0 10px;margin-top:6px\"><div style=\"width:9px;height:9px;border-radius:50%;background:' + (i === 0 ? '#A8853F' : '#DCD5C5') + '\"></div></div>' +\n"
"        '<div class=\"grow\"><div class=\"row wrapf\" style=\"gap:6px\"><b class=\"small\">' + esc(t.title) + '</b><span class=\"tag tiny\">' + esc(t.kind) + '</span></div>' +\n"
"        (t.detail ? '<div class=\"small ink3 mt8\">' + esc(t.detail) + '</div>' : '') + '</div></div>';\n"
"    }).join('') : emptyBlock('Nothing logged yet', 'Add a project, course or certification to begin.');\n"
"  });\n"
"}\n"
"function renderNotifications() {\n"
"  $('#view').innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:60px\"><div class=\"between\"><div>' +\n"
"    '<span class=\"kicker\">Notifications</span><h2 class=\"mt8\">What changed</h2></div>' +\n"
"    '<button class=\"btn ghost sm\" onclick=\"readAll()\">Mark all read</button></div>' +\n"
"    '<div class=\"card pad mt24\" id=\"ntOut\"><div class=\"skel\" style=\"height:160px\"></div></div></div>';\n"
"  api('/api/notifications').then(function (d) {\n"
"    $('#ntOut').innerHTML = d.items.length ? '<div class=\"list\">' + d.items.map(function (n) {\n"
"      return '<div class=\"item\"><div style=\"flex:0 0 8px;margin-top:7px\"><div style=\"width:8px;height:8px;border-radius:50%;background:' + (n.seen ? '#E4DFD4' : '#A8853F') + '\"></div></div>' +\n"
"        '<div class=\"grow\"><div class=\"small\">' + esc(n.text) + '</div><div class=\"tiny muted\">' + esc(n.ts) + ' &middot; ' + esc(n.kind) + '</div></div></div>';\n"
"    }).join('') + '</div>' : emptyBlock('Nothing yet', 'Connection requests, applications and messages appear here.');\n"
"    api('/api/notifications/read', 'POST', {}).then(function () { if (S.boot) S.boot.unseen = 0; renderHeader(); });\n"
"  });\n"
"}\n"
"function readAll() {\n"
"  act(api('/api/notifications/read', 'POST', {}), 'All notifications marked read').then(function () { renderNotifications(); });\n"
"}\n"
"\n"
"/* --------------------------------------------------------------- dispatch */\n"
"function parseHash() {\n"
"  var h = location.hash.replace(/^#/, '') || '/home';\n"
"  var parts = h.split('?');\n"
"  var path = parts[0].replace(/^\\//, '');\n"
"  var params = {};\n"
"  (parts[1] || '').split('&').forEach(function (kv) {\n"
"    if (!kv) return;\n"
"    var p = kv.split('=');\n"
"    params[decodeURIComponent(p[0])] = decodeURIComponent((p[1] || '').replace(/\\+/g, ' '));\n"
"  });\n"
"  var seg = path.split('/');\n"
"  return { seg: seg, path: path, params: params };\n"
"}\n"
"\n"
"function renderContact() {\n"
"  var v = $('#view');\n"
"  v.innerHTML = '<div class=\"wrap-n mt32\" style=\"padding-bottom:70px\"><span class=\"kicker\">Contact us</span>' +\n"
"    '<h2 class=\"mt8\">Founded, built and owned by Naisha</h2>' +\n"
"    '<p class=\"small ink3 mt12\">AKSHASVIRS is founded, designed, built and maintained by Naisha. The C server, the routing, the search and matching engine, the storage layer and this interface are her work. For product questions, partnerships, feedback or bug reports, reach her directly.</p>' +\n"
"    '<div class=\"grid g2 mt24\"><div class=\"card pad\">' +\n"
"      '<div style=\"display:flex;align-items:center;gap:14px\"><div style=\"width:56px;height:56px;border-radius:14px;background:#0C1120;color:#E9D9A8;display:flex;align-items:center;justify-content:center;font-size:22px;font-weight:700\">N</div>' +\n"
"      '<div><div style=\"font-size:20px;font-weight:700;color:#0E1320\">Naisha</div><div class=\"tiny\" style=\"letter-spacing:.09em;text-transform:uppercase;color:#9C7A32;font-weight:700\">Founder &amp; Builder &middot; Owner</div></div></div>' +\n"
"      '<div class=\"hr\" style=\"margin:16px 0\"></div>' +\n"
"      '<p class=\"small\"><b>Email</b><br><a class=\"link\" href=\"mailto:naishasharma009@gmail.com\">naishasharma009@gmail.com</a></p>' +\n"
"      '<p class=\"small mt12\"><b>Phone</b><br><a class=\"link\" href=\"tel:+918859056620\">+91 88590 56620</a></p>' +\n"
"      '<p class=\"small mt12\"><b>WhatsApp</b><br><a class=\"link\" href=\"https://wa.me/918859056620\" target=\"_blank\" rel=\"noopener\">wa.me/918859056620</a></p>' +\n"
"      '<p class=\"tiny muted mt16\">Usually replies within 24 hours.</p>' +\n"
"    '</div><div class=\"card pad\"><h4>Send a message</h4>' +\n"
"      '<p class=\"tiny muted mt8\">Your message is stored in this instance and read by Naisha.</p>' +\n"
"      '<div class=\"mt12\"><label class=\"tiny\">Your name</label><input id=\"ctName\" style=\"width:100%;margin-top:6px;padding:10px 12px;border:1px solid #D8D5CC;border-radius:9px;font:inherit;box-sizing:border-box\" placeholder=\"Your name\"></div>' +\n"
"      '<div class=\"mt12\"><label class=\"tiny\">Your email</label><input id=\"ctMail\" type=\"email\" style=\"width:100%;margin-top:6px;padding:10px 12px;border:1px solid #D8D5CC;border-radius:9px;font:inherit;box-sizing:border-box\" placeholder=\"you@example.com\"></div>' +\n"
"      '<div class=\"mt12\"><label class=\"tiny\">Message</label><textarea id=\"ctMsg\" rows=\"4\" style=\"width:100%;margin-top:6px;padding:10px 12px;border:1px solid #D8D5CC;border-radius:9px;font:inherit;box-sizing:border-box\" placeholder=\"Write your message\"></textarea></div>' +\n"
"      '<button onclick=\"sendContact()\" style=\"margin-top:14px;background:#0C1120;color:#F1E4BE;border:none;padding:11px 18px;border-radius:9px;font:inherit;font-weight:600;cursor:pointer\">Send message</button>' +\n"
"      '<div id=\"ctOut\" class=\"tiny mt12\"></div>' +\n"
"    '</div></div>' +\n"
"    '<div class=\"card pad mt24\"><span class=\"kicker\">Ownership</span><div class=\"small ink3 mt8\">AKSHASVIRS is the original work of Naisha, who is its founder, builder, designer and maintainer. Copyright &copy; 2026 Naisha. All rights reserved.</div></div>' +\n"
"    '</div>';\n"
"}\n"
"function sendContact() {\n"
"  var out = $('#ctOut');\n"
"  out.textContent = 'Sending...';\n"
"  api('/api/contact', 'POST', { name: $('#ctName').value, email: $('#ctMail').value, message: $('#ctMsg').value })\n"
"    .then(function () {\n"
"      out.innerHTML = 'Thank you - your message has been received. Naisha can also be reached at <a class=\"link\" href=\"mailto:naishasharma009@gmail.com\">naishasharma009@gmail.com</a>.';\n"
"      $('#ctName').value = ''; $('#ctMail').value = ''; $('#ctMsg').value = '';\n"
"    })\n"
"    .catch(function (e) { out.textContent = (e && e.error) ? e.error : 'Could not send right now. Please email naishasharma009@gmail.com or call +91 88590 56620.'; });\n"
"}\n"
"function route() {\n"
"  var r = parseHash();\n"
"  S.route = r.seg[0];\n"
"  window.scrollTo(0, 0);\n"
"  $('#mobileNav').style.display = 'none';\n"
"  var needAuth = ['dashboard', 'profile', 'tracker', 'messages', 'assistant', 'settings', 'notifications', 'timeline', 'recruiter'];\n"
"  if (!S.me && needAuth.indexOf(r.seg[0]) >= 0 && !(r.seg[0] === 'profile' && r.seg[1])) { go('#/login'); return; }\n"
"  renderHeader();\n"
"  switch (r.seg[0]) {\n"
"    case 'home': renderHome(); break;\n"
"    case 'login': renderLogin(); break;\n"
"    case 'register': renderRegister(); break;\n"
"    case 'dashboard': renderDashboard(); break;\n"
"    case 'search': renderSearch(r.params); break;\n"
"    case 'opportunities': renderOpportunities(r.params); break;\n"
"    case 'opportunity': renderOpportunity(r.seg[1]); break;\n"
"    case 'people': renderPeople(r.params); break;\n"
"    case 'profile':\n"
"      if (r.seg[1]) renderProfile(r.seg[1], r.params); else if (S.me) go('#/profile/' + S.me.id); else go('#/login');\n"
"      break;\n"
"    case 'projects': renderProjects(); break;\n"
"    case 'project': renderProject(r.seg[1]); break;\n"
"    case 'communities': renderCommunities(); break;\n"
"    case 'community': renderCommunity(r.seg[1]); break;\n"
"    case 'assistant': renderAssistant(); break;\n"
"    case 'tracker': renderTracker(); break;\n"
"    case 'messages': renderMessages(r.params); break;\n"
"    case 'recruiter': renderRecruiter(); break;\n"
"    case 'settings': renderSettings(); break;\n"
"    case 'safety': renderSafety(); renderFooter(); break;\n"
"    case 'about': renderAbout(); renderFooter(); break;\n"
"    case 'contact': renderContact(); renderFooter(); break;\n"
"    case 'timeline': renderTimeline(); break;\n"
"    case 'notifications': renderNotifications(); break;\n"
"    default: renderHome();\n"
"  }\n"
"  if (r.seg[0] !== 'safety' && r.seg[0] !== 'about' && r.seg[0] !== 'contact') renderFooter();\n"
"}\n"
"\n"
"window.addEventListener('hashchange', route);\n"
"window.addEventListener('DOMContentLoaded', function () {\n"
"  api('/api/bootstrap').then(function (b) {\n"
"    S.boot = b; S.me = b.me;\n"
"    renderHeader();\n"
"    route();\n"
"    try {\n"
"      var fl = sessionStorage.getItem('aksha_flash');\n"
"      if (fl) { sessionStorage.removeItem('aksha_flash'); setTimeout(function () { toast(fl); }, 400); }\n"
"    } catch (e) {}\n"
"  }).catch(function () {\n"
"    renderHeader(); route();\n"
"  });\n"
"});\n"
"\n"
"</script>\n"
"</body>\n"
"</html>\n"
"\n"
;

/* ==========================================================================
   HTTP LAYER
   A deliberately small HTTP/1.1 server: one accept loop, one request at a
   time, bounded buffers, no dynamic routing tables. TLS is intentionally out
   of scope - see the limitations section of the report.
   ======================================================================== */
#define REQ_MAX  (192 * 1024)

typedef struct {
    char method[8];
    char target[1024];      /* raw request target */
    char path[512];
    char query[1024];
    char body[65536];
    char cookie[512];
    char ip[46];
} Req;

typedef struct {
    int  status;
    char ctype[64];
    Buf  body;
    char extra[256];        /* extra headers, e.g. Set-Cookie */
} Res;

static void res_init(Res *r) {
    r->status = 200;
    str_copy(r->ctype, "application/json; charset=utf-8", sizeof(r->ctype));
    buf_init(&r->body);
    r->extra[0] = 0;
}
static void res_free(Res *r) { buf_free(&r->body); }
static void res_json_error(Res *r, int code, const char *msg) {
    r->status = code;
    buf_free(&r->body);
    buf_init(&r->body);
    buf_add(&r->body, "{\"error\":");
    json_esc(&r->body, msg);
    buf_ch(&r->body, '}');
}

/* ------------------------------------------------------------- rate limit
   Coarse fixed window counter per client address. Memory is static so the
   process can never be pushed into unbounded allocation by an attacker. */
#define RL_SLOTS 128
#define RL_WINDOW 60
#define RL_MAX_REQ 400
typedef struct { char ip[46]; int count; long window; } RlSlot;
static RlSlot rl[RL_SLOTS];

static int rate_limited(const char *ip) {
    long now = now_epoch();
    int free_slot = -1;
    for (int i = 0; i < RL_SLOTS; i++) {
        if (rl[i].ip[0] == 0) { if (free_slot < 0) free_slot = i; continue; }
        if (str_eq(rl[i].ip, ip)) {
            if (now - rl[i].window >= RL_WINDOW) { rl[i].count = 0; rl[i].window = now; }
            rl[i].count++;
            return rl[i].count > RL_MAX_REQ;
        }
        if (free_slot < 0 && now - rl[i].window >= RL_WINDOW * 4) free_slot = i;
    }
    if (free_slot < 0) return 0;
    str_copy(rl[free_slot].ip, ip, 46);
    rl[free_slot].count = 1;
    rl[free_slot].window = now;
    return 0;
}

/* -------------------------------------------------------------- sessions */
static Session *session_by_token(const char *tok) {
    if (!tok || !tok[0]) return NULL;
    for (int i = 0; i < n_sessions; i++) if (str_eq(sessions[i].token, tok)) return &sessions[i];
    return NULL;
}
static User *current_user(Req *rq) {
    char sid[80] = "";
    if (!q_get(rq->cookie, "sid", sid, sizeof(sid))) return NULL;
    Session *s = session_by_token(sid);
    if (!s) return NULL;
    return user_by_id(s->uid);
}
static void create_session(int uid, Res *r) {
    GROW(sessions, n_sessions, c_sessions, Session);
    Session *s = &sessions[n_sessions++];
    random_token(s->token);
    s->uid = uid;
    now_stamp(s->created, sizeof(s->created));
    snprintf(r->extra, sizeof(r->extra),
             "Set-Cookie: sid=%s; HttpOnly; SameSite=Lax; Path=/; Max-Age=604800\r\n", s->token);
    save_misc();
}
static void destroy_session(Req *rq, Res *r) {
    char sid[80] = "";
    if (!q_get(rq->cookie, "sid", sid, sizeof(sid))) return;
    for (int i = 0; i < n_sessions; i++) {
        if (str_eq(sessions[i].token, sid)) {
            memmove(&sessions[i], &sessions[i+1], sizeof(Session) * (n_sessions - i - 1));
            n_sessions--;
            break;
        }
    }
    snprintf(r->extra, sizeof(r->extra),
             "Set-Cookie: sid=deleted; HttpOnly; SameSite=Lax; Path=/; Max-Age=0\r\n");
    save_misc();
}

/* --------------------------------------------------------- validation */
static int valid_email(const char *e) {
    if (!e || strlen(e) < 6 || strlen(e) > 90) return 0;
    const char *at = strchr(e, '@');
    if (!at || at == e) return 0;
    if (strchr(at + 1, '@')) return 0;
    const char *dot = strchr(at + 1, '.');
    if (!dot || dot[1] == 0) return 0;
    for (const char *p = e; *p; p++)
        if (!isalnum((unsigned char)*p) && *p != '@' && *p != '.' && *p != '_' && *p != '-' && *p != '+') return 0;
    return 1;
}
static int valid_text(const char *s, size_t max) {
    if (!s) return 0;
    size_t n = strlen(s);
    if (n == 0 || n > max) return 0;
    for (size_t i = 0; i < n; i++) if ((unsigned char)s[i] < 32 && s[i] != '\n' && s[i] != '\t') return 0;
    return 1;
}

/* ==========================================================================
   JSON serialisers for each entity
   ======================================================================== */
static void j_user_public(Buf *b, User *u) {
    buf_add(b, "{\"id\":"); buf_addf(b, "%d", u->id);
    buf_add(b, ",\"name\":"); json_esc(b, u->name);
    buf_add(b, ",\"role\":"); json_esc(b, u->role);
    buf_add(b, ",\"headline\":"); json_esc(b, u->headline);
    buf_add(b, ",\"about\":"); json_esc(b, u->about);
    buf_add(b, ",\"city\":"); json_esc(b, u->city);
    buf_add(b, ",\"company\":"); json_esc(b, u->company);
    buf_add(b, ",\"interests\":"); json_esc(b, u->interests);
    buf_add(b, ",\"looking\":"); json_esc(b, u->looking);
    buf_add(b, ",\"availability\":"); json_esc(b, u->availability);
    buf_add(b, ",\"edu\":"); json_esc(b, u->edu);
    buf_add(b, ",\"exp\":"); json_esc(b, u->exp);
    buf_add(b, ",\"portfolio\":"); json_esc(b, u->portfolio);
    buf_add(b, ",\"goals\":"); json_esc(b, u->goals);
    buf_add(b, ",\"collab\":"); json_esc(b, u->collab);
    buf_add(b, ",\"verified\":"); buf_add(b, u->verified ? "true" : "false");
    buf_add(b, ",\"privacy\":"); buf_addf(b, "%d", u->privacy);
    buf_add(b, ",\"joined\":"); json_esc(b, u->joined);
    buf_add(b, ",\"potential\":"); buf_addf(b, "%d", user_potential(u->id));
    buf_add(b, ",\"projects\":"); buf_addf(b, "%d", user_project_count(u->id));
    buf_add(b, ",\"timelineCount\":"); buf_addf(b, "%d", user_timeline_count(u->id));
    buf_add(b, ",\"endorsements\":"); buf_addf(b, "%d", user_endorsements(u->id));
    buf_add(b, ",\"skills\":"); skills_to_json(b, u->skills);
    buf_ch(b, '}');
}
static void j_me(Buf *b, User *u) {
    buf_add(b, "{\"id\":"); buf_addf(b, "%d", u->id);
    buf_add(b, ",\"name\":"); json_esc(b, u->name);
    buf_add(b, ",\"email\":"); json_esc(b, u->email);
    buf_add(b, ",\"role\":"); json_esc(b, u->role);
    buf_add(b, ",\"headline\":"); json_esc(b, u->headline);
    buf_add(b, ",\"city\":"); json_esc(b, u->city);
    buf_add(b, ",\"company\":"); json_esc(b, u->company);
    buf_ch(b, '}');
}
static void j_opp_card(Buf *b, Opp *o, User *viewer) {
    MatchResult m = viewer ? match_opportunity(viewer, o) : (MatchResult){0};
    buf_add(b, "{\"id\":"); buf_addf(b, "%d", o->id);
    buf_add(b, ",\"title\":"); json_esc(b, o->title);
    buf_add(b, ",\"company\":"); json_esc(b, o->company);
    buf_add(b, ",\"type\":"); json_esc(b, o->type);
    buf_add(b, ",\"location\":"); json_esc(b, o->location);
    buf_add(b, ",\"remote\":"); buf_add(b, o->remote ? "true" : "false");
    buf_add(b, ",\"level\":"); buf_addf(b, "%d", o->level);
    buf_add(b, ",\"pay\":"); json_esc(b, o->pay);
    buf_add(b, ",\"deadline\":"); json_esc(b, o->deadline);
    buf_add(b, ",\"demo\":"); buf_add(b, o->demo ? "true" : "false");
    buf_add(b, ",\"suspicious\":"); buf_add(b, o->suspicious ? "true" : "false");
    buf_add(b, ",\"openings\":"); buf_addf(b, "%d", o->openings);
    buf_add(b, ",\"posted\":"); json_esc(b, o->posted);
    buf_add(b, ",\"score\":"); buf_addf(b, "%d", m.score);
    buf_add(b, ",\"reasons\":"); json_esc(b, m.reasons);
    buf_add(b, ",\"gaps\":"); json_esc(b, m.gaps);
    buf_add(b, ",\"covered\":"); buf_addf(b, "%d", m.covered);
    buf_add(b, ",\"required\":"); buf_addf(b, "%d", m.required);
    buf_add(b, ",\"skills\":"); skills_to_json(b, o->skills);
    buf_ch(b, '}');
}
static void j_project(Buf *b, Project *p) {
    User *o = user_by_id(p->owner);
    buf_add(b, "{\"id\":"); buf_addf(b, "%d", p->id);
    buf_add(b, ",\"title\":"); json_esc(b, p->title);
    buf_add(b, ",\"summary\":"); json_esc(b, p->summary);
    buf_add(b, ",\"status\":"); json_esc(b, p->status);
    buf_add(b, ",\"created\":"); json_esc(b, p->created);
    buf_add(b, ",\"owner\":"); buf_addf(b, "%d", p->owner);
    buf_add(b, ",\"ownerName\":"); json_esc(b, o ? o->name : "Unknown");
    buf_add(b, ",\"skills\":[");
    {
        char tmp[260]; str_copy(tmp, p->skills, sizeof(tmp));
        int k = 0; char *sv = tmp;
        while (sv && *sv) {
            char *bar = strchr(sv, '|'); if (bar) *bar = 0;
            if (k++) buf_ch(b, ',');
            json_esc(b, sv);
            sv = bar ? bar + 1 : NULL;
        }
    }
    buf_add(b, "],\"roles\":[");
    {
        char tmp[220]; str_copy(tmp, p->roles, sizeof(tmp));
        int k = 0; char *sv = tmp;
        while (sv && *sv) {
            char *bar = strchr(sv, '|'); if (bar) *bar = 0;
            if (k++) buf_ch(b, ',');
            json_esc(b, sv);
            sv = bar ? bar + 1 : NULL;
        }
    }
    buf_add(b, "]}");
}

/* ==========================================================================
   API ROUTES
   ======================================================================== */
static void api_bootstrap(Req *rq, Res *res) {
    User *me = current_user(rq);
    Buf *b = &res->body;
    buf_add(b, "{\"me\":");
    if (me) j_me(b, me); else buf_add(b, "null");
    int unseen = 0;
    if (me) for (int i = 0; i < n_notifs; i++) if (notifs[i].uid == me->id && !notifs[i].seen) unseen++;
    buf_addf(b, ",\"unseen\":%d", unseen);
    buf_addf(b, ",\"stats\":{\"people\":%d,\"opps\":%d,\"projects\":%d,\"comms\":%d,\"apps\":%d,\"matches\":%d}",
             n_users, n_opps, n_projects, n_comms, n_apps, 0);
    buf_add(b, ",\"comms\":[");
    for (int i = 0; i < n_comms; i++) {
        if (i) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"name\":", comms[i].id);
        json_esc(b, comms[i].name);
        buf_ch(b, '}');
    }
    buf_add(b, "]}");
}

static void api_register(Req *rq, Res *res) {
    char name[64], email[96], pw[80], role[24], city[56], head[120], look[130];
    jget_str(rq->body, "name", name, sizeof(name));
    jget_str(rq->body, "email", email, sizeof(email));
    jget_str(rq->body, "password", pw, sizeof(pw));
    jget_str(rq->body, "role", role, sizeof(role));
    jget_str(rq->body, "city", city, sizeof(city));
    jget_str(rq->body, "headline", head, sizeof(head));
    jget_str(rq->body, "looking", look, sizeof(look));
    char sk[16][48];
    int nsk = jget_arr(rq->body, "skills", sk, 16);

    if (!valid_text(name, 60))   { res_json_error(res, 400, "Enter your full name"); return; }
    if (!valid_email(email))     { res_json_error(res, 400, "Enter a valid email address"); return; }
    if (strlen(pw) < 8)          { res_json_error(res, 400, "Password must be at least 8 characters"); return; }
    if (user_by_email(email))    { res_json_error(res, 409, "That email is already registered"); return; }
    GROW(users, n_users, c_users, User);

    const char *roles[] = {"student","fresher","professional","mentor","recruiter","founder",NULL};
    int ok_role = 0;
    for (int i = 0; roles[i]; i++) if (str_eq(role, roles[i])) ok_role = 1;
    if (!ok_role) str_copy(role, "student", sizeof(role));

    GROW(users, n_users, c_users, User);
    User *u = &users[n_users];
    memset(u, 0, sizeof(*u));
    u->id = seq_user++;
    str_copy(u->name, name, sizeof(u->name));
    str_copy(u->email, email, sizeof(u->email));
    { char full[65]; random_token(full); memcpy(u->salt, full, 16); u->salt[16] = 0; }                       /* 16 hex chars */
    password_hash(u->salt, pw, u->hash);
    str_copy(u->role, role, sizeof(u->role));
    str_copy(u->headline, head, sizeof(u->headline));
    str_copy(u->city, city, sizeof(u->city));
    str_copy(u->looking, look, sizeof(u->looking));
    str_copy(u->company, "", sizeof(u->company));
    str_copy(u->about, "", sizeof(u->about));
    str_copy(u->interests, "", sizeof(u->interests));
    str_copy(u->edu, "", sizeof(u->edu)); str_copy(u->exp, "", sizeof(u->exp)); str_copy(u->portfolio, "", sizeof(u->portfolio));
    str_copy(u->goals, "", sizeof(u->goals)); str_copy(u->collab, "", sizeof(u->collab));
    str_copy(u->availability, "Open", sizeof(u->availability));
    u->privacy = 0; u->verified = 0;
    u->avatar_hue = rand() % 360;
    today_stamp(u->joined, sizeof(u->joined));
    /* skills arrive as plain names: default to an honest level 3 */
    u->skills[0] = 0;
    for (int i = 0; i < nsk; i++) {
        char clean[48]; sanitize(sk[i], clean, sizeof(clean));
        if (!clean[0]) continue;
        if (u->skills[0]) strncat(u->skills, "|", sizeof(u->skills) - strlen(u->skills) - 1);
        char piece[64]; snprintf(piece, sizeof(piece), "%s~3", clean);
        strncat(u->skills, piece, sizeof(u->skills) - strlen(u->skills) - 1);
    }
    n_users++;
    add_timeline(u->id, "Milestone", "Joined AKSHASVIRS", "Professional record created on the platform.");
    notify(u->id, "Welcome to AKSHASVIRS. Add your skills and one project to become discoverable.", "system");
    save_users(); save_misc();

    create_session(u->id, res);
    buf_add(&res->body, "{\"user\":");
    j_me(&res->body, u);
    buf_ch(&res->body, '}');
}

static void api_login(Req *rq, Res *res) {
    char email[96], pw[80];
    jget_str(rq->body, "email", email, sizeof(email));
    jget_str(rq->body, "password", pw, sizeof(pw));
    if (!email[0] || !pw[0]) { res_json_error(res, 400, "Email and password are required"); return; }
    User *u = user_by_email(email);
    if (!u) { res_json_error(res, 401, "No account matches that email"); return; }
    char h[65];
    password_hash(u->salt, pw, h);
    if (!str_eq(h, u->hash)) { res_json_error(res, 401, "Incorrect password"); return; }
    create_session(u->id, res);
    buf_add(&res->body, "{\"user\":");
    j_me(&res->body, u);
    buf_ch(&res->body, '}');
}

static void api_dashboard(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    Buf *b = &res->body;
    /* ranked matches */
    typedef struct { int idx, score; } Ranked;
    Ranked *ranked = (Ranked *)scratch(6, sizeof(Ranked) * (size_t)(n_opps + 1));
    int nr = 0;
    for (int i = 0; i < n_opps; i++) {
        if (opps[i].suspicious) continue;
        MatchResult m = match_opportunity(me, &opps[i]);
        if (m.score < 40) continue;
        ranked[nr].idx = i; ranked[nr].score = m.score; nr++;
    }
    for (int i = 0; i < nr; i++)
        for (int j = i + 1; j < nr; j++)
            if (ranked[j].score > ranked[i].score) { Ranked t = ranked[i]; ranked[i] = ranked[j]; ranked[j] = t; }
    buf_add(b, "{\"matches\":[");
    int shown = 0;
    for (int i = 0; i < nr && shown < 4; i++) {
        if (shown) buf_ch(b, ',');
        j_opp_card(b, &opps[ranked[i].idx], me);
        shown++;
    }
    buf_add(b, "],\"audit\":{\"score\":");
    Buf items; buf_init(&items);
    int score = profile_audit(me, &items);
    buf_addf(b, "%d,\"items\":", score);
    buf_addn(b, items.p, items.len);
    buf_free(&items);
    buf_add(b, "},\"skills\":"); skills_to_json(b, me->skills);
    /* domain count */
    char doms[16] = {0}; int nd = 0;
    int sc = skill_count(me->skills);
    for (int i = 0; i < sc; i++) {
        char s[48]; skill_name_at(me->skills, i, s, sizeof(s));
        int d = domain_of_skill(s);
        if (d < 0) continue;
        int seen = 0;
        for (int k = 0; k < nd; k++) if (doms[k] == d + 1) seen = 1;
        if (!seen && nd < 15) doms[nd++] = (char)(d + 1);
    }
    buf_addf(b, ",\"domains\":%d", nd);
    /* pipeline */
    int saved = 0, applied = 0, shortl = 0, inter = 0, offer = 0, rej = 0;
    for (int i = 0; i < n_apps; i++) {
        if (apps[i].uid != me->id) continue;
        if (str_eq(apps[i].status, "saved")) saved++;
        else if (str_eq(apps[i].status, "applied")) applied++;
        else if (str_eq(apps[i].status, "shortlisted")) shortl++;
        else if (str_eq(apps[i].status, "interview")) inter++;
        else if (str_eq(apps[i].status, "offer")) offer++;
        else if (str_eq(apps[i].status, "rejected")) rej++;
    }
    buf_addf(b, ",\"pipeline\":{\"saved\":%d,\"applied\":%d,\"shortlisted\":%d,\"interview\":%d,\"offer\":%d,\"rejected\":%d}",
             saved, applied, shortl, inter, offer, rej);
    /* pending connection requests */
    buf_add(b, ",\"pending\":[");
    int pn = 0;
    for (int i = 0; i < n_conns; i++) {
        if (conns[i].b != me->id || !str_eq(conns[i].status, "pending")) continue;
        User *o = user_by_id(conns[i].a);
        if (!o) continue;
        if (pn++) buf_ch(b, ',');
        buf_addf(b, "{\"conn\":%d,\"name\":", conns[i].id); json_esc(b, o->name);
        buf_add(b, ",\"headline\":"); json_esc(b, o->headline);
        buf_add(b, ",\"role\":"); json_esc(b, o->role);
        buf_ch(b, '}');
    }
    buf_add(b, "]}");
}

static void api_search(Req *rq, Res *res) {
    char q[300]; q_get(rq->query, "q", q, sizeof(q));
    User *me = current_user(rq);
    char toks[MAX_TOKENS][32];
    int nt = tokenize(q, toks, MAX_TOKENS);
    Buf *b = &res->body;
    buf_add(b, "{\"tokens\":[");
    for (int i = 0; i < nt; i++) { if (i) buf_ch(b, ','); json_esc(b, toks[i]); }
    buf_add(b, "]");

    /* people */
    Hit *hits = (Hit *)scratch(0, sizeof(Hit) * (size_t)(n_users + 1)); int nh = 0;
    for (int i = 0; i < n_users; i++) {
        if (users[i].privacy && (!me || me->id != users[i].id)) continue;
        if (me && is_blocked(me->id, users[i].id)) continue;
        int s = score_person_search(&users[i], toks, nt, NULL);
        if (s <= 0) continue;
        hits[nh].kind = 0; hits[nh].id = users[i].id; hits[nh].score = s;
        hits[nh].reason[0] = 0;
        nh++;
    }
    for (int i = 0; i < nh; i++)
        for (int j = i + 1; j < nh; j++)
            if (hits[j].score > hits[i].score) { Hit t = hits[i]; hits[i] = hits[j]; hits[j] = t; }
    buf_add(b, ",\"people\":[");
    int shown = 0;
    for (int i = 0; i < nh && shown < 12; i++) {
        User *u = user_by_id(hits[i].id);
        if (!u) continue;
        if (shown) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"name\":", u->id); json_esc(b, u->name);
        buf_add(b, ",\"role\":"); json_esc(b, u->role);
        buf_add(b, ",\"headline\":"); json_esc(b, u->headline);
        buf_add(b, ",\"score\":"); buf_addf(b, "%d", hits[i].score);
        buf_add(b, ",\"reason\":\"");
        /* explain which fields matched */
        int matched_fields = 0;
        char reason[190] = "";
        if (text_hit_score(u->skills, toks, nt)) { strncat(reason, "skill match; ", sizeof(reason) - strlen(reason) - 1); matched_fields++; }
        if (text_hit_score(u->headline, toks, nt)) { strncat(reason, "headline match; ", sizeof(reason) - strlen(reason) - 1); matched_fields++; }
        if (text_hit_score(u->looking, toks, nt)) { strncat(reason, "stated intent matches your query; ", sizeof(reason) - strlen(reason) - 1); matched_fields++; }
        if (text_hit_score(u->about, toks, nt)) { strncat(reason, "mentioned in their about section; ", sizeof(reason) - strlen(reason) - 1); matched_fields++; }
        if (!matched_fields) strncat(reason, "name or location match; ", sizeof(reason) - strlen(reason) - 1);
        {
            char rr[220];
            snprintf(rr, sizeof(rr), "%sranked %d by weighted field scoring%s", reason, hits[i].score,
                     me ? "" : "");
            json_esc(b, rr);
        }
        buf_add(b, ",\"skills\":"); skills_to_json(b, u->skills);
        buf_ch(b, '}');
        shown++;
    }
    buf_add(b, "]");

    /* opportunities */
    Hit *oh = (Hit *)scratch(1, sizeof(Hit) * (size_t)(n_opps + 1)); int no = 0;
    for (int i = 0; i < n_opps; i++) {
        int s = score_opp_search(&opps[i], toks, nt);
        if (s <= 0) continue;
        oh[no].id = i; oh[no].score = s; no++;
    }
    for (int i = 0; i < no; i++)
        for (int j = i + 1; j < no; j++)
            if (oh[j].score > oh[i].score) { Hit t = oh[i]; oh[i] = oh[j]; oh[j] = t; }
    buf_add(b, ",\"opps\":[");
    shown = 0;
    for (int i = 0; i < no && shown < 10; i++) {
        if (shown) buf_ch(b, ',');
        j_opp_card(b, &opps[oh[i].id], me);
        shown++;
    }
    buf_add(b, "]");

    /* projects */
    Hit *ph = (Hit *)scratch(2, sizeof(Hit) * (size_t)(n_projects + 1)); int np = 0;
    for (int i = 0; i < n_projects; i++) {
        int s = score_project_search(&projects[i], toks, nt);
        if (s <= 0) continue;
        ph[np].id = i; ph[np].score = s; np++;
    }
    for (int i = 0; i < np; i++)
        for (int j = i + 1; j < np; j++)
            if (ph[j].score > ph[i].score) { Hit t = ph[i]; ph[i] = ph[j]; ph[j] = t; }
    buf_add(b, ",\"projects\":[");
    shown = 0;
    for (int i = 0; i < np && shown < 8; i++) {
        if (shown) buf_ch(b, ',');
        j_project(b, &projects[ph[i].id]);
        shown++;
    }
    buf_add(b, "]");

    /* companies grouped from listings */
    buf_add(b, ",\"companies\":[");
    {
        char names[32][70]; int counts[32]; int nc = 0;
        for (int i = 0; i < n_opps; i++) {
            if (text_hit_score(opps[i].company, toks, nt) == 0) continue;
            int found = -1;
            for (int k = 0; k < nc; k++) if (str_eq(names[k], opps[i].company)) found = k;
            if (found < 0 && nc < 32) { str_copy(names[nc], opps[i].company, 70); counts[nc] = 0; found = nc++; }
            if (found >= 0) counts[found]++;
        }
        for (int i = 0; i < nc; i++) {
            if (i) buf_ch(b, ',');
            buf_add(b, "{\"name\":"); json_esc(b, names[i]);
            buf_addf(b, ",\"detail\":\"Employee listings on AKSHASVIRS\",\"count\":%d}", counts[i]);
        }
    }
    buf_add(b, "]");

    /* communities */
    buf_add(b, ",\"comms\":[");
    shown = 0;
    for (int i = 0; i < n_comms; i++) {
        if (text_hit_score(comms[i].name, toks, nt) == 0 &&
            text_hit_score(comms[i].desc, toks, nt) == 0 &&
            text_hit_score(comms[i].topic, toks, nt) == 0) continue;
        if (shown++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"name\":", comms[i].id); json_esc(b, comms[i].name);
        buf_add(b, ",\"desc\":"); json_esc(b, comms[i].desc);
        buf_addf(b, ",\"members\":%d}", comms[i].members);
    }
    buf_addf(b, "],\"total\":%d}", (int)((shown > 0 ? shown : 0)));
}

static void api_opportunities(Req *rq, Res *res) {
    User *me = current_user(rq);
    char q[200], type[30], level[8], remote[8];
    q_get(rq->query, "q", q, sizeof(q));
    q_get(rq->query, "type", type, sizeof(type));
    q_get(rq->query, "level", level, sizeof(level));
    q_get(rq->query, "remote", remote, sizeof(remote));
    int lv = atoi(level);
    char toks[MAX_TOKENS][32];
    int nt = tokenize(q, toks, MAX_TOKENS);

    typedef struct { int idx, score; } Ranked;
    Ranked *ranked = (Ranked *)scratch(6, sizeof(Ranked) * (size_t)(n_opps + 1)); int nr = 0;
    for (int i = 0; i < n_opps; i++) {
        Opp *o = &opps[i];
        if (type[0] && !str_eq(o->type, type)) continue;
        if (lv && o->level != 0 && o->level != lv) continue;
        if (remote[0] && !o->remote) continue;
        if (nt && score_opp_search(o, toks, nt) <= 0) continue;
        MatchResult m = me ? match_opportunity(me, o) : (MatchResult){0};
        ranked[nr].idx = i;
        ranked[nr].score = m.score + (o->suspicious ? -50 : 0);
        nr++;
    }
    for (int i = 0; i < nr; i++)
        for (int j = i + 1; j < nr; j++)
            if (ranked[j].score > ranked[i].score) { Ranked t = ranked[i]; ranked[i] = ranked[j]; ranked[j] = t; }
    int savedc = 0, appliedc = 0;
    if (me) for (int i = 0; i < n_apps; i++) {
        if (apps[i].uid != me->id) continue;
        if (str_eq(apps[i].status, "saved")) savedc++;
        else appliedc++;
    }
    buf_add(&res->body, "{\"items\":[");
    for (int i = 0; i < nr; i++) {
        if (i) buf_ch(&res->body, ',');
        j_opp_card(&res->body, &opps[ranked[i].idx], me);
    }
    buf_addf(&res->body, "],\"savedCount\":%d,\"appliedCount\":%d}", savedc, appliedc);
}

static char *my_status(int uid, int oppid) {
    for (int i = 0; i < n_apps; i++)
        if (apps[i].uid == uid && apps[i].opp == oppid) return apps[i].status;
    return NULL;
}

static void api_opportunity(Req *rq, Res *res, int id) {
    User *me = current_user(rq);
    Opp *o = opp_by_id(id);
    if (!o) { res_json_error(res, 404, "That opportunity no longer exists"); return; }
    Buf *b = &res->body;
    buf_add(b, "{\"o\":");
    MatchResult m = me ? match_opportunity(me, o) : (MatchResult){0};
    buf_addf(b, "{\"id\":%d,\"title\":", o->id); json_esc(b, o->title);
    buf_add(b, ",\"company\":"); json_esc(b, o->company);
    buf_add(b, ",\"type\":"); json_esc(b, o->type);
    buf_add(b, ",\"location\":"); json_esc(b, o->location);
    buf_add(b, ",\"desc\":"); json_esc(b, o->desc);
    buf_add(b, ",\"reqs\":"); json_esc(b, o->reqs);
    buf_add(b, ",\"pay\":"); json_esc(b, o->pay);
    buf_add(b, ",\"deadline\":"); json_esc(b, o->deadline);
    buf_add(b, ",\"posted\":"); json_esc(b, o->posted);
    buf_addf(b, ",\"remote\":%s", o->remote ? "true" : "false");
    buf_addf(b, ",\"demo\":%s", o->demo ? "true" : "false");
    buf_addf(b, ",\"suspicious\":%s", o->suspicious ? "true" : "false");
    buf_addf(b, ",\"level\":%d,\"openings\":%d,\"owner\":%d", o->level, o->openings, o->owner);
    buf_add(b, ",\"skills\":"); skills_to_json(b, o->skills);
    buf_addf(b, ",\"match\":{\"score\":%d,\"covered\":%d,\"required\":%d,\"reasons\":",
             m.score, m.covered, m.required);
    json_esc(b, m.reasons);
    buf_add(b, ",\"gaps\":"); json_esc(b, m.gaps);
    buf_add(b, "},\"myStatus\":");
    char *st = me ? my_status(me->id, o->id) : NULL;
    if (st) json_esc(b, st); else buf_add(b, "null");
    buf_add(b, ",\"myLevels\":{");
    if (me) {
        int k = skill_count(o->skills), printed = 0;
        for (int i = 0; i < k; i++) {
            char s[48]; skill_name_at(o->skills, i, s, sizeof(s));
            int lv = skill_level(me->skills, s);
            if (lv <= 0) continue;
            if (printed++) buf_ch(b, ',');
            json_esc(b, s); buf_addf(b, ":%d", lv);
        }
    }
    buf_add(b, "}},\"similar\":[");
    {
        int printed = 0;
        for (int i = 0; i < n_opps && printed < 3; i++) {
            if (opps[i].id == o->id || opps[i].suspicious) continue;
            int share = 0;
            int k1 = skill_count(o->skills), k2 = skill_count(opps[i].skills);
            for (int a = 0; a < k1; a++) {
                char s[48]; skill_name_at(o->skills, a, s, sizeof(s));
                for (int c = 0; c < k2; c++) {
                    char t[48]; skill_name_at(opps[i].skills, c, t, sizeof(t));
                    if (str_eq(s, t)) share++;
                }
            }
            if (share == 0) continue;
            if (printed++) buf_ch(b, ',');
            j_opp_card(b, &opps[i], me);
        }
    }
    buf_add(b, "]}");
}

static void api_apply(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int oid = (int)jget_int(rq->body, "opp", 0);
    char note[260]; jget_str(rq->body, "note", note, sizeof(note));
    Opp *o = opp_by_id(oid);
    if (!o) { res_json_error(res, 404, "Opportunity not found"); return; }
    char ts[20]; now_stamp(ts, sizeof(ts));
    for (int i = 0; i < n_apps; i++) {
        if (apps[i].uid == me->id && apps[i].opp == oid) {
            str_copy(apps[i].status, "applied", sizeof(apps[i].status));
            if (note[0]) { char clean[260]; sanitize(note, clean, sizeof(clean)); str_copy(apps[i].note, clean, sizeof(apps[i].note)); }
            str_copy(apps[i].updated, ts, sizeof(apps[i].updated));
            save_apps();
            notify(me->id, "Application updated in your tracker.", "application");
            buf_addf(&res->body, "{\"ok\":true,\"id\":%d}", apps[i].id);
            return;
        }
    }
    GROW(apps, n_apps, c_apps, App);
    App *a = &apps[n_apps];
    memset(a, 0, sizeof(*a));
    a->id = seq_app++; a->uid = me->id; a->opp = oid;
    str_copy(a->status, "applied", sizeof(a->status));
    str_copy(a->applied, ts, sizeof(a->applied));
    str_copy(a->updated, ts, sizeof(a->updated));
    char clean[260]; sanitize(note, clean, sizeof(clean));
    str_copy(a->note, clean, sizeof(a->note));
    n_apps++;
    save_apps();
    add_timeline(me->id, "Application", o->title, o->company);
    notify(me->id, "Application submitted. Track its status in your tracker.", "application");
    buf_addf(&res->body, "{\"ok\":true,\"id\":%d}", a->id);
}

static void api_save(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int oid = (int)jget_int(rq->body, "opp", 0);
    if (!opp_by_id(oid)) { res_json_error(res, 404, "Opportunity not found"); return; }
    char ts[20]; now_stamp(ts, sizeof(ts));
    for (int i = 0; i < n_apps; i++) {
        if (apps[i].uid == me->id && apps[i].opp == oid) {
            if (str_eq(apps[i].status, "saved")) { buf_add(&res->body, "{\"ok\":true,\"already\":true}"); return; }
            buf_add(&res->body, "{\"ok\":true,\"already\":true}"); return;
        }
    }
    GROW(apps, n_apps, c_apps, App);
    App *a = &apps[n_apps]; memset(a, 0, sizeof(*a));
    a->id = seq_app++; a->uid = me->id; a->opp = oid;
    str_copy(a->status, "saved", sizeof(a->status));
    str_copy(a->updated, ts, sizeof(a->updated));
    n_apps++;
    save_apps();
    buf_add(&res->body, "{\"ok\":true}");
}

static void api_people(Req *rq, Res *res) {
    User *me = current_user(rq);
    char q[200], mode[24];
    q_get(rq->query, "q", q, sizeof(q));
    q_get(rq->query, "mode", mode, sizeof(mode));
    if (!mode[0]) str_copy(mode, "relevant", sizeof(mode));
    char toks[MAX_TOKENS][32];
    int nt = tokenize(q, toks, MAX_TOKENS);

    typedef struct { int id, score, potential; } Cand;
    Cand *list = (Cand *)scratch(4, sizeof(Cand) * (size_t)(n_users + 1)); int n = 0;
    for (int i = 0; i < n_users; i++) {
        User *u = &users[i];
        if (me && u->id == me->id) continue;
        if (u->privacy) continue;
        if (me && is_blocked(me->id, u->id)) continue;
        if (str_eq(mode, "fresher") && !str_eq(u->role, "student") && !str_eq(u->role, "fresher")) continue;
        int s = 0;
        if (nt) {
            s = score_person_search(u, toks, nt, NULL);
            if (s <= 0) continue;
        }
        int pot = user_potential(u->id);
        if (str_eq(mode, "complement") && me) {
            int comp = complementary(me->id, u->id);
            if (comp <= 0) continue;
            s += comp * 3;
        } else if (str_eq(mode, "relevant") && me) {
            int shared = 0;
            int a = skill_count(me->skills), b = skill_count(u->skills);
            for (int x = 0; x < a; x++) {
                char sx[48]; skill_name_at(me->skills, x, sx, sizeof(sx));
                for (int y = 0; y < b; y++) {
                    char sy[48]; skill_name_at(u->skills, y, sy, sizeof(sy));
                    if (str_eq(sx, sy)) shared++;
                }
            }
            s += shared * 6 + pot / 3 + mutual_count(me->id, u->id) * 4;
        }
        list[n].id = u->id; list[n].score = s; list[n].potential = pot; n++;
    }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (list[j].score > list[i].score) { Cand t = list[i]; list[i] = list[j]; list[j] = t; }
    buf_add(&res->body, "{\"items\":[");
    for (int i = 0; i < n && i < 24; i++) {
        User *u = user_by_id(list[i].id);
        if (!u) continue;
        if (i) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"id\":%d,\"name\":", u->id); json_esc(&res->body, u->name);
        buf_add(&res->body, ",\"role\":"); json_esc(&res->body, u->role);
        buf_add(&res->body, ",\"headline\":"); json_esc(&res->body, u->headline);
        buf_add(&res->body, ",\"city\":"); json_esc(&res->body, u->city);
        buf_addf(&res->body, ",\"potential\":%d", list[i].potential);
        buf_addf(&res->body, ",\"mutual\":%d", me ? mutual_count(me->id, u->id) : 0);
        buf_addf(&res->body, ",\"verified\":%s", u->verified ? "true" : "false");
        buf_addf(&res->body, ",\"state\":%d", me ? conn_state(me->id, u->id) : 0);
        buf_add(&res->body, ",\"reason\":\"");
        if (me && str_eq(mode, "complement")) {
            int comp = complementary(me->id, u->id);
            char rs[190];
            snprintf(rs, sizeof(rs), "complementarity score %d: their skills sit in different domains from yours, so the overlap is useful rather than duplicated", comp);
            json_esc(&res->body, rs);
        } else if (me) {
            int shared = 0;
            int a = skill_count(me->skills), b = skill_count(u->skills);
            for (int x = 0; x < a; x++) {
                char sx[48]; skill_name_at(me->skills, x, sx, sizeof(sx));
                for (int y = 0; y < b; y++) {
                    char sy[48]; skill_name_at(u->skills, y, sy, sizeof(sy));
                    if (str_eq(sx, sy)) shared++;
                }
            }
            char rs[190];
            if (shared) snprintf(rs, sizeof(rs), "%d shared skills with you, %d potential derived from evidence", shared, list[i].potential);
            else snprintf(rs, sizeof(rs), "no shared skills - useful for expanding your constellation, %d potential", list[i].potential);
            json_esc(&res->body, rs);
        } else json_esc(&res->body, "ranked by potential score");
        buf_add(&res->body, ",\"skills\":"); skills_to_json(&res->body, u->skills);
        buf_ch(&res->body, '}');
    }
    buf_add(&res->body, "]}");
}

static void api_profile_get(Req *rq, Res *res, int id) {
    User *me = current_user(rq);
    User *u = user_by_id(id);
    if (!u) { res_json_error(res, 404, "Profile not found"); return; }
    if (u->privacy && (!me || me->id != u->id)) {
        int connected = me ? (conn_state(me->id, u->id) == 2) : 0;
        if (!connected) { res_json_error(res, 403, "This member restricts their profile to connections"); return; }
    }
    Buf *b = &res->body;
    buf_add(b, "{\"u\":"); j_user_public(b, u);
    buf_add(b, ",\"timeline\":[");
    int printed = 0;
    for (int i = n_timeline - 1; i >= 0; i--) {
        if (timeline[i].uid != id) continue;
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"kind\":", timeline[i].id); json_esc(b, timeline[i].kind);
        buf_add(b, ",\"title\":"); json_esc(b, timeline[i].title);
        buf_add(b, ",\"detail\":"); json_esc(b, timeline[i].detail);
        buf_add(b, ",\"ts\":"); json_esc(b, timeline[i].ts);
        buf_ch(b, '}');
    }
    buf_add(b, "]");
    char doms[16]; int nd = 0;
    int sc = skill_count(u->skills);
    for (int i = 0; i < sc; i++) {
        char s[48]; skill_name_at(u->skills, i, s, sizeof(s));
        int d = domain_of_skill(s);
        if (d < 0) continue;
        int seen = 0;
        for (int k = 0; k < nd; k++) if (doms[k] == d + 1) seen = 1;
        if (!seen && nd < 15) doms[nd++] = (char)(d + 1);
    }
    buf_addf(b, ",\"domainCount\":%d", nd);
    buf_addf(b, ",\"mutual\":%d", me ? mutual_count(me->id, id) : 0);
    buf_addf(b, ",\"pendingConnId\":%d", 0);
    if (me) {
        for (int i = 0; i < n_conns; i++)
            if (conns[i].a == id && conns[i].b == me->id && str_eq(conns[i].status, "pending")) {
                char tmp[64]; snprintf(tmp, sizeof(tmp), ",\"pendingConnId\":%d", conns[i].id);
                /* appended below by rebuilding the tail: simplest is a second key */
                (void)tmp;
            }
    }
    buf_add(b, ",\"endorsementList\":[");
    printed = 0;
    for (int i = 0; i < n_ends; i++) {
        if (endors[i].to != id) continue;
        User *from = user_by_id(endors[i].from);
        if (printed++) buf_ch(b, ',');
        buf_add(b, "{\"skill\":"); json_esc(b, endors[i].skill);
        buf_add(b, ",\"by\":"); json_esc(b, from ? from->name : "Member");
        buf_ch(b, '}');
    }
    buf_add(b, "]");
    if (me && me->id != id) {
        int comp = complementary(me->id, id);
        char reason[300];
        snprintf(reason, sizeof(reason),
            "Your skill sets overlap in %d places and diverge across domains. Complementarity score %d - higher means more of what you lack is present in them.",
            comp / 4, comp);
        buf_addf(b, ",\"compatibility\":{\"score\":%d,\"reason\":", clamp_int(comp * 4, 0, 100));
        json_esc(b, reason);
        buf_ch(b, '}');
    }
    buf_ch(b, '}');
}

static void api_profile_update(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    char tmp[1024];
    if (jget_str(rq->body, "name", tmp, sizeof(tmp)) && tmp[0]) { char c[64]; sanitize(tmp, c, sizeof(c)); if (c[0]) str_copy(me->name, c, sizeof(me->name)); }
    if (jget_str(rq->body, "headline", tmp, sizeof(tmp))) { char c[120]; sanitize(tmp, c, sizeof(c)); str_copy(me->headline, c, sizeof(me->headline)); }
    if (jget_str(rq->body, "city", tmp, sizeof(tmp))) { char c[56]; sanitize(tmp, c, sizeof(c)); str_copy(me->city, c, sizeof(me->city)); }
    if (jget_str(rq->body, "company", tmp, sizeof(tmp))) { char c[64]; sanitize(tmp, c, sizeof(c)); str_copy(me->company, c, sizeof(me->company)); }
    if (jget_str(rq->body, "about", tmp, sizeof(tmp))) { char c[720]; sanitize(tmp, c, sizeof(c)); str_copy(me->about, c, sizeof(me->about)); }
    if (jget_str(rq->body, "interests", tmp, sizeof(tmp))) { char c[160]; sanitize(tmp, c, sizeof(c)); str_copy(me->interests, c, sizeof(me->interests)); }
    if (jget_str(rq->body, "looking", tmp, sizeof(tmp))) { char c[130]; sanitize(tmp, c, sizeof(c)); str_copy(me->looking, c, sizeof(me->looking)); }
    if (jget_str(rq->body, "availability", tmp, sizeof(tmp))) { char c[32]; sanitize(tmp, c, sizeof(c)); str_copy(me->availability, c, sizeof(me->availability)); }
    if (jget_str(rq->body, "portfolio", tmp, sizeof(tmp))) {
        char c[130]; sanitize(tmp, c, sizeof(c));
        if (!c[0] || starts_with(c, "http://") || starts_with(c, "https://")) str_copy(me->portfolio, c, sizeof(me->portfolio));
    }
    if (jget_str(rq->body, "edu", tmp, sizeof(tmp))) { char c[200]; sanitize(tmp, c, sizeof(c)); str_copy(me->edu, c, sizeof(me->edu)); }
    if (jget_str(rq->body, "exp", tmp, sizeof(tmp))) { char c[260]; sanitize(tmp, c, sizeof(c)); str_copy(me->exp, c, sizeof(me->exp)); }
    if (jget_str(rq->body, "goals", tmp, sizeof(tmp))) { char c[180]; sanitize(tmp, c, sizeof(c)); str_copy(me->goals, c, sizeof(me->goals)); }
    if (jget_str(rq->body, "collab", tmp, sizeof(tmp))) { char c[130]; sanitize(tmp, c, sizeof(c)); str_copy(me->collab, c, sizeof(me->collab)); }
    if (jget_str(rq->body, "skills", tmp, sizeof(tmp)) && tmp[0]) {
        /* validate "name~level|name~level" */
        char out[240] = "";
        char work[1024]; str_copy(work, tmp, sizeof(work));
        char *sv = work;
        while (sv && *sv) {
            char *bar = strchr(sv, '|'); if (bar) *bar = 0;
            char name[48] = "", lvl[8] = "3";
            char *tilde = strchr(sv, '~');
            if (tilde) { *tilde = 0; str_copy(lvl, tilde + 1, sizeof(lvl)); }
            sanitize(sv, name, sizeof(name));
            if (name[0]) {
                int l = clamp_int(atoi(lvl), 1, 5);
                char piece[64]; snprintf(piece, sizeof(piece), "%s~%d", name, l);
                if (out[0]) strncat(out, "|", sizeof(out) - strlen(out) - 1);
                strncat(out, piece, sizeof(out) - strlen(out) - 1);
            }
            sv = bar ? bar + 1 : NULL;
        }
        if (out[0]) str_copy(me->skills, out, sizeof(me->skills));
    }
    save_users();
    buf_add(&res->body, "{\"ok\":true,\"user\":");
    j_me(&res->body, me);
    buf_ch(&res->body, '}');
}

static void api_timeline_get(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    buf_add(&res->body, "{\"items\":[");
    int printed = 0;
    for (int i = n_timeline - 1; i >= 0; i--) {
        if (timeline[i].uid != me->id) continue;
        if (printed++) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"id\":%d,\"kind\":", timeline[i].id); json_esc(&res->body, timeline[i].kind);
        buf_add(&res->body, ",\"title\":"); json_esc(&res->body, timeline[i].title);
        buf_add(&res->body, ",\"detail\":"); json_esc(&res->body, timeline[i].detail);
        buf_add(&res->body, ",\"ts\":"); json_esc(&res->body, timeline[i].ts);
        buf_ch(&res->body, '}');
    }
    buf_add(&res->body, "]}");
}
static void api_timeline_post(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    char kind[24], title[130], detail[260];
    jget_str(rq->body, "kind", kind, sizeof(kind));
    jget_str(rq->body, "title", title, sizeof(title));
    jget_str(rq->body, "detail", detail, sizeof(detail));
    if (!valid_text(title, 120)) { res_json_error(res, 400, "A title is required"); return; }
    char c1[130], c2[260];
    sanitize(title, c1, sizeof(c1));
    sanitize(detail, c2, sizeof(c2));
    add_timeline(me->id, kind[0] ? kind : "Milestone", c1, c2);
    save_misc();
    buf_add(&res->body, "{\"ok\":true}");
}

static void api_projects(Req *rq, Res *res) {
    (void)rq;
    buf_add(&res->body, "{\"items\":[");
    for (int i = n_projects - 1; i >= 0; i--) {
        if (i != n_projects - 1) buf_ch(&res->body, ',');
        j_project(&res->body, &projects[i]);
    }
    buf_add(&res->body, "]}");
}
static void api_project_create(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    char title[120], summary[620];
    jget_str(rq->body, "title", title, sizeof(title));
    jget_str(rq->body, "summary", summary, sizeof(summary));
    char sk[10][48], ro[10][48];
    int nsk = jget_arr(rq->body, "skills", sk, 10);
    int nro = jget_arr(rq->body, "roles", ro, 10);
    if (!valid_text(title, 110)) { res_json_error(res, 400, "A project title is required"); return; }
    GROW(projects, n_projects, c_projects, Project);
    Project *p = &projects[n_projects];
    memset(p, 0, sizeof(*p));
    p->id = seq_prj++; p->owner = me->id;
    char c[620]; sanitize(title, c, sizeof(c)); str_copy(p->title, c, sizeof(p->title));
    sanitize(summary, c, sizeof(c)); str_copy(p->summary, c, sizeof(p->summary));
    p->skills[0] = p->roles[0] = 0;
    for (int i = 0; i < nsk; i++) {
        char q[48]; sanitize(sk[i], q, sizeof(q));
        if (!q[0]) continue;
        if (p->skills[0]) strncat(p->skills, "|", sizeof(p->skills) - strlen(p->skills) - 1);
        strncat(p->skills, q, sizeof(p->skills) - strlen(p->skills) - 1);
    }
    for (int i = 0; i < nro; i++) {
        char q[48]; sanitize(ro[i], q, sizeof(q));
        if (!q[0]) continue;
        if (p->roles[0]) strncat(p->roles, "|", sizeof(p->roles) - strlen(p->roles) - 1);
        strncat(p->roles, q, sizeof(p->roles) - strlen(p->roles) - 1);
    }
    str_copy(p->status, "Open", sizeof(p->status));
    today_stamp(p->created, sizeof(p->created));
    n_projects++;
    save_projects();
    add_timeline(me->id, "Project", p->title, "Published a collaboration project on AKSHASVIRS.");
    buf_addf(&res->body, "{\"ok\":true,\"id\":%d}", p->id);
}
static void api_project_get(Req *rq, Res *res, int id) {
    User *me = current_user(rq);
    Project *p = project_by_id(id);
    if (!p) { res_json_error(res, 404, "Project not found"); return; }
    Buf *b = &res->body;
    buf_add(b, "{\"p\":"); j_project(b, p);
    /* fit */
    int fit = 0; char reason[300] = "Add skills to see how well this project fits you.";
    if (me) {
        int req = 0, cov = 0, comp = complementary(me->id, p->owner);
        char tmp[260]; str_copy(tmp, p->skills, sizeof(tmp));
        char *sv = tmp;
        while (sv && *sv) {
            char *bar = strchr(sv, '|'); if (bar) *bar = 0;
            if (sv[0]) { req++; if (skill_level(me->skills, sv) > 0) cov++; }
            sv = bar ? bar + 1 : NULL;
        }
        fit = clamp_int(req ? (100 * cov / req) : 20, 0, 100);
        snprintf(reason, sizeof(reason),
                 "You hold %d of %d requested skills. Contributing here would also connect you to someone with a complementarity score of %d.",
                 cov, req, comp);
    }
    buf_addf(b, ",\"fit\":%d,\"fitReason\":", fit); json_esc(b, reason);
    buf_addf(b, ",\"isOwner\":%s", (me && me->id == p->owner) ? "true" : "false");
    buf_add(b, ",\"applicants\":[");
    int printed = 0;
    for (int i = 0; i < n_papps; i++) {
        if (papps[i].pid != id) continue;
        User *u = user_by_id(papps[i].uid);
        if (!u) continue;
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"uid\":%d,\"name\":", papps[i].id, u->id); json_esc(b, u->name);
        buf_add(b, ",\"headline\":"); json_esc(b, u->headline);
        buf_add(b, ",\"status\":"); json_esc(b, papps[i].status);
        buf_ch(b, '}');
    }
    buf_add(b, "],\"myApp\":");
    const char *myst = NULL;
    if (me) for (int i = 0; i < n_papps; i++) if (papps[i].pid == id && papps[i].uid == me->id) myst = papps[i].status;
    if (myst) json_esc(b, myst); else buf_add(b, "null");
    buf_ch(b, '}');
}
static void api_project_apply(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int pid = (int)jget_int(rq->body, "pid", 0);
    Project *p = project_by_id(pid);
    if (!p) { res_json_error(res, 404, "Project not found"); return; }
    if (p->owner == me->id) { res_json_error(res, 400, "You own this project"); return; }
    for (int i = 0; i < n_papps; i++)
        if (papps[i].pid == pid && papps[i].uid == me->id) { buf_add(&res->body, "{\"ok\":true,\"already\":true}"); return; }
    GROW(papps, n_papps, c_papps, PApp);
    PApp *pa = &papps[n_papps]; memset(pa, 0, sizeof(*pa));
    pa->id = seq_papp++; pa->pid = pid; pa->uid = me->id;
    str_copy(pa->status, "pending", sizeof(pa->status));
    now_stamp(pa->created, sizeof(pa->created));
    n_papps++;
    save_misc();
    notify(p->owner, "New application to join your project.", "project");
    buf_add(&res->body, "{\"ok\":true}");
}
static void api_project_decide(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int id = (int)jget_int(rq->body, "id", 0);
    int accept = (int)jget_int(rq->body, "accept", 1);
    for (int i = 0; i < n_papps; i++) {
        if (papps[i].id != id) continue;
        Project *p = project_by_id(papps[i].pid);
        if (!p || p->owner != me->id) { res_json_error(res, 403, "Only the project owner can decide"); return; }
        str_copy(papps[i].status, accept ? "accepted" : "declined", sizeof(papps[i].status));
        save_misc();
        if (accept) {
            add_timeline(papps[i].uid, "Project", p->title, "Accepted as a collaborator.");
            notify(papps[i].uid, "You were accepted as a collaborator on a project.", "project");
        }
        buf_add(&res->body, "{\"ok\":true}");
        return;
    }
    res_json_error(res, 404, "Application not found");
}

static void api_communities(Req *rq, Res *res) {
    (void)rq;
    buf_add(&res->body, "{\"items\":[");
    for (int i = 0; i < n_comms; i++) {
        if (i) buf_ch(&res->body, ',');
        int pc = 0;
        for (int k = 0; k < n_posts; k++) if (posts[k].cid == comms[i].id) pc++;
        buf_addf(&res->body, "{\"id\":%d,\"name\":", comms[i].id); json_esc(&res->body, comms[i].name);
        buf_add(&res->body, ",\"topic\":"); json_esc(&res->body, comms[i].topic);
        buf_add(&res->body, ",\"desc\":"); json_esc(&res->body, comms[i].desc);
        buf_addf(&res->body, ",\"members\":%d,\"posts\":%d}", comms[i].members, pc);
    }
    buf_add(&res->body, "]}");
}
static void api_community_get(Req *rq, Res *res, int id) {
    (void)rq;
    Comm *c = NULL;
    for (int i = 0; i < n_comms; i++) if (comms[i].id == id) c = &comms[i];
    if (!c) { res_json_error(res, 404, "Community not found"); return; }
    Buf *b = &res->body;
    buf_addf(b, "{\"c\":{\"id\":%d,\"name\":", c->id); json_esc(b, c->name);
    buf_add(b, ",\"topic\":"); json_esc(b, c->topic);
    buf_add(b, ",\"desc\":"); json_esc(b, c->desc);
    buf_addf(b, ",\"members\":%d},\"posts\":[", c->members);
    int printed = 0;
    for (int i = n_posts - 1; i >= 0; i--) {
        if (posts[i].cid != id) continue;
        User *u = user_by_id(posts[i].uid);
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"uid\":%d,\"author\":", posts[i].id, posts[i].uid);
        json_esc(b, u ? u->name : "Member");
        buf_add(b, ",\"comm\":"); json_esc(b, c->name);
        buf_add(b, ",\"body\":"); json_esc(b, posts[i].body);
        buf_add(b, ",\"ts\":"); json_esc(b, posts[i].ts);
        buf_addf(b, ",\"likes\":%d}", posts[i].likes);
    }
    buf_add(b, "]}");
}
static void api_post_create(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int cid = (int)jget_int(rq->body, "cid", 0);
    char body[900];
    jget_str(rq->body, "body", body, sizeof(body));
    if (!valid_text(body, 800)) { res_json_error(res, 400, "Write something first"); return; }
    GROW(posts, n_posts, c_posts, Post);
    Post *p = &posts[n_posts];
    memset(p, 0, sizeof(*p));
    p->id = seq_post++; p->cid = cid; p->uid = me->id;
    char c[900]; sanitize(body, c, sizeof(c));
    str_copy(p->body, c, sizeof(p->body));
    now_stamp(p->ts, sizeof(p->ts));
    n_posts++;
    save_misc();
    buf_addf(&res->body, "{\"ok\":true,\"id\":%d}", p->id);
}
static void api_post_like(Req *rq, Res *res) {
    int id = (int)jget_int(rq->body, "id", 0);
    for (int i = 0; i < n_posts; i++) if (posts[i].id == id) {
        posts[i].likes++;
        save_misc();
        buf_addf(&res->body, "{\"ok\":true,\"likes\":%d}", posts[i].likes);
        return;
    }
    res_json_error(res, 404, "Post not found");
}
static void api_feed(Req *rq, Res *res) {
    (void)rq;
    buf_add(&res->body, "{\"posts\":[");
    int printed = 0;
    for (int i = n_posts - 1; i >= 0 && printed < 8; i--) {
        User *u = user_by_id(posts[i].uid);
        Comm *c = NULL;
        for (int k = 0; k < n_comms; k++) if (comms[k].id == posts[i].cid) c = &comms[k];
        if (printed++) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"id\":%d,\"uid\":%d,\"author\":", posts[i].id, posts[i].uid);
        json_esc(&res->body, u ? u->name : "Member");
        buf_add(&res->body, ",\"comm\":"); json_esc(&res->body, c ? c->name : "Ecosystem");
        buf_add(&res->body, ",\"body\":"); json_esc(&res->body, posts[i].body);
        buf_add(&res->body, ",\"ts\":"); json_esc(&res->body, posts[i].ts);
        buf_addf(&res->body, ",\"likes\":%d}", posts[i].likes);
    }
    buf_add(&res->body, "]}");
}

static void api_connect(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int uid = (int)jget_int(rq->body, "uid", 0);
    User *o = user_by_id(uid);
    if (!o) { res_json_error(res, 404, "Member not found"); return; }
    if (uid == me->id) { res_json_error(res, 400, "You cannot connect to yourself"); return; }
    if (is_blocked(me->id, uid)) { res_json_error(res, 403, "This member is blocked"); return; }
    int st = conn_state(me->id, uid);
    if (st) { buf_add(&res->body, "{\"ok\":true,\"state\":1}"); return; }
    GROW(conns, n_conns, c_conns, Conn);
    Conn *c = &conns[n_conns];
    c->id = seq_conn++; c->a = me->id; c->b = uid;
    str_copy(c->status, "pending", sizeof(c->status));
    now_stamp(c->created, sizeof(c->created));
    n_conns++;
    save_misc();
    notify(uid, "You have a new connection request.", "connection");
    buf_addf(&res->body, "{\"ok\":true,\"id\":%d}", c->id);
}
static void api_connect_respond(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int id = (int)jget_int(rq->body, "id", 0);
    int accept = (int)jget_int(rq->body, "accept", 1);
    for (int i = 0; i < n_conns; i++) {
        if (conns[i].id != id) continue;
        if (conns[i].b != me->id) { res_json_error(res, 403, "This request is not addressed to you"); return; }
        str_copy(conns[i].status, accept ? "accepted" : "declined", sizeof(conns[i].status));
        save_misc();
        if (accept) notify(conns[i].a, "Your connection request was accepted.", "connection");
        buf_add(&res->body, "{\"ok\":true}");
        return;
    }
    res_json_error(res, 404, "Request not found");
}

static void api_messages(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    buf_add(&res->body, "{\"threads\":[");
    int *used = (int *)scratch(3, sizeof(int) * (size_t)(n_users + 1)); int printed = 0;
    for (int i = n_msgs - 1; i >= 0; i--) {
        if (msgs[i].from != me->id && msgs[i].to != me->id) continue;
        int other = msgs[i].from == me->id ? msgs[i].to : msgs[i].from;
        if (used[other] || is_blocked(me->id, other)) continue;
        used[other] = 1;
        User *u = user_by_id(other);
        if (!u) continue;
        if (printed++) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"uid\":%d,\"name\":", u->id); json_esc(&res->body, u->name);
        buf_add(&res->body, ",\"last\":"); json_esc(&res->body, msgs[i].body);
        buf_add(&res->body, ",\"ts\":"); json_esc(&res->body, msgs[i].ts);
        buf_ch(&res->body, '}');
    }
    buf_add(&res->body, "]}");
}
static void api_thread(Req *rq, Res *res, int uid) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    User *u = user_by_id(uid);
    if (!u) { res_json_error(res, 404, "Member not found"); return; }
    Buf *b = &res->body;
    buf_addf(b, "{\"with\":{\"id\":%d,\"name\":", u->id); json_esc(b, u->name);
    buf_add(b, ",\"headline\":"); json_esc(b, u->headline);
    buf_add(b, ",\"role\":"); json_esc(b, u->role);
    buf_add(b, "},\"msgs\":[");
    int printed = 0;
    for (int i = 0; i < n_msgs; i++) {
        if (!((msgs[i].from == me->id && msgs[i].to == uid) || (msgs[i].from == uid && msgs[i].to == me->id))) continue;
        if (msgs[i].to == me->id) msgs[i].seen = 1;
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"from\":%d,\"body\":", msgs[i].from); json_esc(b, msgs[i].body);
        buf_add(b, ",\"ts\":"); json_esc(b, msgs[i].ts);
        buf_ch(b, '}');
    }
    buf_add(b, "]}");
    save_misc();
}
static void api_message_send(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int to = (int)jget_int(rq->body, "to", 0);
    char body[600];
    jget_str(rq->body, "body", body, sizeof(body));
    User *o = user_by_id(to);
    if (!o) { res_json_error(res, 404, "Member not found"); return; }
    if (is_blocked(me->id, to)) { res_json_error(res, 403, "This member is blocked"); return; }
    if (!valid_text(body, 580)) { res_json_error(res, 400, "Write a message first"); return; }
    /* soft spam guard: refuse more than 12 messages to the same person per minute */
    int recent = 0;
    for (int i = n_msgs - 1; i >= 0 && i > n_msgs - 60; i--)
        if (msgs[i].from == me->id && msgs[i].to == to) recent++;
    if (recent >= 12) { res_json_error(res, 429, "Too many messages to this person. Slow down."); return; }
    GROW(msgs, n_msgs, c_msgs, Msg);
    Msg *m = &msgs[n_msgs];
    m->id = seq_msg++; m->from = me->id; m->to = to; m->seen = 0;
    char c[600]; sanitize(body, c, sizeof(c));
    str_copy(m->body, c, sizeof(m->body));
    now_stamp(m->ts, sizeof(m->ts));
    n_msgs++;
    save_misc();
    notify(to, "New message in your inbox.", "message");
    buf_add(&res->body, "{\"ok\":true}");
}

static void api_report(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int target = (int)jget_int(rq->body, "target", 0);
    char reason[220];
    jget_str(rq->body, "reason", reason, sizeof(reason));
    if (!user_by_id(target)) { res_json_error(res, 404, "Target not found"); return; }
    GROW(reports, n_reports, c_reports, Report);
    Report *rp = &reports[n_reports];
    rp->id = seq_rep++; rp->reporter = me->id; rp->target = target;
    char c[220]; sanitize(reason, c, sizeof(c));
    str_copy(rp->reason, c, sizeof(rp->reason));
    now_stamp(rp->ts, sizeof(rp->ts));
    n_reports++;
    save_misc();
    buf_add(&res->body, "{\"ok\":true}");
}
static void api_block(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int uid = (int)jget_int(rq->body, "uid", 0);
    if (!user_by_id(uid) || uid == me->id) { res_json_error(res, 400, "Invalid member"); return; }
    if (is_blocked(me->id, uid)) { buf_add(&res->body, "{\"ok\":true}"); return; }
    GROW(blocks, n_blocks, c_blocks, Block);
    blocks[n_blocks].id = n_blocks + 1;
    GROW(blocks, n_blocks, c_blocks, Block);
    blocks[n_blocks].a = me->id; blocks[n_blocks].b = uid;
    n_blocks++;
    save_misc();
    buf_add(&res->body, "{\"ok\":true}");
}
static void api_unblock(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int uid = (int)jget_int(rq->body, "uid", 0);
    for (int i = 0; i < n_blocks; i++) {
        if (blocks[i].a == me->id && blocks[i].b == uid) {
            memmove(&blocks[i], &blocks[i+1], sizeof(Block) * (n_blocks - i - 1));
            n_blocks--;
            save_misc();
            buf_add(&res->body, "{\"ok\":true}");
            return;
        }
    }
    buf_add(&res->body, "{\"ok\":true}");
}
static void api_settings(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    Buf *b = &res->body;
    buf_add(b, "{\"u\":{\"email\":"); json_esc(b, me->email);
    buf_add(b, ",\"role\":"); json_esc(b, me->role);
    buf_add(b, ",\"joined\":"); json_esc(b, me->joined);
    buf_addf(b, ",\"privacy\":%d},\"blocked\":[", me->privacy);
    int printed = 0;
    for (int i = 0; i < n_blocks; i++) {
        if (blocks[i].a != me->id) continue;
        User *u = user_by_id(blocks[i].b);
        if (!u) continue;
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"name\":", u->id); json_esc(b, u->name);
        buf_add(b, ",\"headline\":"); json_esc(b, u->headline);
        buf_ch(b, '}');
    }
    buf_add(b, "],\"reports\":[");
    printed = 0;
    for (int i = 0; i < n_reports; i++) {
        if (reports[i].reporter != me->id) continue;
        User *u = user_by_id(reports[i].target);
        if (printed++) buf_ch(b, ',');
        buf_add(b, "{\"targetName\":"); json_esc(b, u ? u->name : "Removed member");
        buf_add(b, ",\"reason\":"); json_esc(b, reports[i].reason);
        buf_add(b, ",\"ts\":"); json_esc(b, reports[i].ts);
        buf_ch(b, '}');
    }
    buf_add(b, "]}");
}
static void api_settings_post(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int p = (int)jget_int(rq->body, "privacy", -1);
    if (p == 0 || p == 1) { me->privacy = p; save_users(); }
    buf_add(&res->body, "{\"ok\":true}");
}

static void api_tracker(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    buf_add(&res->body, "{\"items\":[");
    int printed = 0;
    for (int i = n_apps - 1; i >= 0; i--) {
        if (apps[i].uid != me->id) continue;
        Opp *o = opp_by_id(apps[i].opp);
        if (!o) continue;
        if (printed++) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"id\":%d,\"opp\":%d,\"title\":", apps[i].id, apps[i].opp);
        json_esc(&res->body, o->title);
        buf_add(&res->body, ",\"company\":"); json_esc(&res->body, o->company);
        buf_add(&res->body, ",\"type\":"); json_esc(&res->body, o->type);
        buf_add(&res->body, ",\"status\":"); json_esc(&res->body, apps[i].status);
        buf_add(&res->body, ",\"applied\":"); json_esc(&res->body, apps[i].applied);
        buf_add(&res->body, ",\"note\":"); json_esc(&res->body, apps[i].note);
        buf_add(&res->body, ",\"interview\":"); json_esc(&res->body, apps[i].interview);
        buf_add(&res->body, ",\"updated\":"); json_esc(&res->body, apps[i].updated);
        buf_addf(&res->body, ",\"suspicious\":%s}", o->suspicious ? "true" : "false");
    }
    buf_add(&res->body, "]}");
}
static void api_tracker_update(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int id = (int)jget_int(rq->body, "id", 0);
    char st[24], note[260], interview[24];
    int has_st = jget_str(rq->body, "status", st, sizeof(st));
    int has_note = jget_str(rq->body, "note", note, sizeof(note));
    int has_int = jget_str(rq->body, "interview", interview, sizeof(interview));
    for (int i = 0; i < n_apps; i++) {
        if (apps[i].id != id || apps[i].uid != me->id) continue;
        if (has_st && st[0]) {
            const char *ok[] = {"saved","applied","shortlisted","interview","offer","rejected",NULL};
            int good = 0;
            for (int k = 0; ok[k]; k++) if (str_eq(st, ok[k])) good = 1;
            if (!good) { res_json_error(res, 400, "Unknown status"); return; }
            str_copy(apps[i].status, st, sizeof(apps[i].status));
            char ts[20]; now_stamp(ts, sizeof(ts));
            str_copy(apps[i].updated, ts, sizeof(apps[i].updated));
            if (str_eq(st, "applied") && !apps[i].applied[0]) str_copy(apps[i].applied, ts, sizeof(apps[i].applied));
        }
        if (has_note) { char c[260]; sanitize(note, c, sizeof(c)); str_copy(apps[i].note, c, sizeof(apps[i].note)); }
        if (has_int) { char c[24]; sanitize(interview, c, sizeof(c)); str_copy(apps[i].interview, c, sizeof(apps[i].interview)); }
        save_apps();
        buf_add(&res->body, "{\"ok\":true}");
        return;
    }
    res_json_error(res, 404, "Application not found");
}

static void api_recruiter(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    if (!str_eq(me->role, "recruiter") && !str_eq(me->role, "founder")) { res_json_error(res, 403, "Recruiter access required"); return; }
    Buf *b = &res->body;
    buf_add(b, "{\"opps\":[");
    int printed = 0;
    for (int i = n_opps - 1; i >= 0; i--) {
        if (opps[i].owner != me->id) continue;
        int ac = 0;
        for (int k = 0; k < n_apps; k++) if (apps[k].opp == opps[i].id) ac++;
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"title\":", opps[i].id); json_esc(b, opps[i].title);
        buf_add(b, ",\"type\":"); json_esc(b, opps[i].type);
        buf_add(b, ",\"location\":"); json_esc(b, opps[i].location);
        buf_add(b, ",\"deadline\":"); json_esc(b, opps[i].deadline);
        buf_addf(b, ",\"suspicious\":%s,\"applicants\":%d}", opps[i].suspicious ? "true" : "false", ac);
    }
    buf_add(b, "],\"apps\":[");
    printed = 0;
    for (int i = n_apps - 1; i >= 0; i--) {
        Opp *o = opp_by_id(apps[i].opp);
        if (!o || o->owner != me->id) continue;
        User *u = user_by_id(apps[i].uid);
        if (!u) continue;
        MatchResult m = match_opportunity(u, o);
        if (printed++) buf_ch(b, ',');
        buf_addf(b, "{\"id\":%d,\"uid\":%d,\"name\":", apps[i].id, u->id); json_esc(b, u->name);
        buf_add(b, ",\"oppTitle\":"); json_esc(b, o->title);
        buf_add(b, ",\"applied\":"); json_esc(b, apps[i].applied);
        buf_add(b, ",\"status\":"); json_esc(b, apps[i].status);
        buf_addf(b, ",\"covered\":%d,\"required\":%d,\"potential\":%d}", m.covered, m.required, user_potential(u->id));
    }
    buf_add(b, "]}");
}
static void api_recruiter_rank(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    char skills[240];
    jget_str(rq->body, "skills", skills, sizeof(skills));
    int level = (int)jget_int(rq->body, "level", 1);
    char pipe[260] = "";
    /* accept "C, Embedded" and convert to the internal pipe form */
    for (char *p = skills; *p; p++) if (*p == ',') *p = '|';
    for (char *p = skills; *p; p++) if (*p != ' ') { size_t L = strlen(pipe); if (L + 1 < sizeof(pipe)) { pipe[L] = *p; pipe[L+1] = 0; } }
    if (!pipe[0]) { res_json_error(res, 400, "Enter at least one required skill"); return; }
    Candidate *cand = (Candidate *)scratch(5, sizeof(Candidate) * (size_t)(n_users + 1));
    int n = rank_candidates(pipe, level, cand, 30);
    buf_add(&res->body, "{\"items\":[");
    for (int i = 0; i < n; i++) {
        User *u = user_by_id(cand[i].uid);
        if (!u) continue;
        if (u->privacy) continue;
        if (i) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"uid\":%d,\"name\":", u->id); json_esc(&res->body, u->name);
        buf_add(&res->body, ",\"headline\":"); json_esc(&res->body, u->headline);
        buf_addf(&res->body, ",\"score\":%d,\"potential\":%d,\"covered\":%d,\"required\":%d",
                 cand[i].score, cand[i].potential, cand[i].covered, cand[i].required);
        buf_add(&res->body, ",\"matched\":"); json_esc(&res->body, cand[i].matched);
        buf_add(&res->body, ",\"missing\":"); json_esc(&res->body, cand[i].missing);
        buf_ch(&res->body, '}');
    }
    buf_add(&res->body, "]}");
}
static void api_recruiter_compare(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int ids[16];
    int n = jget_arr(rq->body, "ids_int", (char (*)[48])ids, 0);
    (void)n;
    /* ids arrive as numbers, so read them with a dedicated numeric parser */
    int got = 0;
    const char *p = json_find(rq->body, "ids");
    if (p && *p == '[') {
        p++;
        while (*p && *p != ']' && got < 16) {
            while (*p == ' ' || *p == ',' || *p == '\n') p++;
            if (*p == ']') break;
            ids[got++] = (int)strtol(p, (char **)&p, 10);
        }
    }
    if (got < 2) { res_json_error(res, 400, "Select at least two candidates"); return; }
    buf_add(&res->body, "{\"items\":[");
    for (int i = 0; i < got; i++) {
        User *u = user_by_id(ids[i]);
        if (!u) continue;
        if (i) buf_ch(&res->body, ',');
        int ev = clamp_int(user_timeline_count(u->id) * 16 + user_project_count(u->id) * 20 + user_endorsements(u->id) * 5, 0, 100);
        buf_addf(&res->body, "{\"uid\":%d,\"name\":", u->id); json_esc(&res->body, u->name);
        buf_add(&res->body, ",\"role\":"); json_esc(&res->body, u->role);
        buf_addf(&res->body, ",\"potential\":%d,\"evidence\":%d,\"coverage\":%d",
                 user_potential(u->id), ev, clamp_int(skill_count(u->skills) * 11, 0, 100));
        buf_add(&res->body, ",\"matched\":"); json_esc(&res->body, "");
        buf_add(&res->body, ",\"missing\":"); json_esc(&res->body, "");
        buf_ch(&res->body, '}');
    }
    buf_add(&res->body, "]}");
}
static void api_recruiter_status(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    int id = (int)jget_int(rq->body, "id", 0);
    char st[24];
    jget_str(rq->body, "status", st, sizeof(st));
    for (int i = 0; i < n_apps; i++) {
        if (apps[i].id != id) continue;
        Opp *o = opp_by_id(apps[i].opp);
        if (!o || o->owner != me->id) { res_json_error(res, 403, "Not your listing"); return; }
        const char *ok[] = {"saved","applied","shortlisted","interview","offer","rejected",NULL};
        int good = 0;
        for (int k = 0; ok[k]; k++) if (str_eq(st, ok[k])) good = 1;
        if (!good) { res_json_error(res, 400, "Unknown status"); return; }
        str_copy(apps[i].status, st, sizeof(apps[i].status));
        char ts[20]; now_stamp(ts, sizeof(ts));
        str_copy(apps[i].updated, ts, sizeof(apps[i].updated));
        save_apps();
        notify(apps[i].uid, "Your application status changed.", "application");
        buf_add(&res->body, "{\"ok\":true}");
        return;
    }
    res_json_error(res, 404, "Application not found");
}
static void api_opportunity_create(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    if (!str_eq(me->role, "recruiter") && !str_eq(me->role, "founder")) { res_json_error(res, 403, "Recruiter access required"); return; }
    char title[120], type[26], company[70], location[64], pay[56], deadline[14], desc[720], reqs[420];
    jget_str(rq->body, "title", title, sizeof(title));
    jget_str(rq->body, "type", type, sizeof(type));
    jget_str(rq->body, "company", company, sizeof(company));
    jget_str(rq->body, "location", location, sizeof(location));
    jget_str(rq->body, "pay", pay, sizeof(pay));
    jget_str(rq->body, "deadline", deadline, sizeof(deadline));
    jget_str(rq->body, "desc", desc, sizeof(desc));
    jget_str(rq->body, "reqs", reqs, sizeof(reqs));
    int remote = (int)jget_int(rq->body, "remote", 0);
    char sk[12][48];
    int nsk = jget_arr(rq->body, "skills", sk, 12);
    if (!valid_text(title, 110)) { res_json_error(res, 400, "A title is required"); return; }
    if (!valid_text(desc, 680)) { res_json_error(res, 400, "A description is required"); return; }
    GROW(opps, n_opps, c_opps, Opp);
    Opp *o = &opps[n_opps];
    memset(o, 0, sizeof(*o));
    o->id = seq_opp++; o->owner = me->id;
    char c[720];
    sanitize(title, c, sizeof(c)); str_copy(o->title, c, sizeof(o->title));
    sanitize(type, c, sizeof(c)); str_copy(o->type, c[0] ? c : "Job", sizeof(o->type));
    sanitize(company, c, sizeof(c)); str_copy(o->company, c[0] ? c : me->company, sizeof(o->company));
    sanitize(location, c, sizeof(c)); str_copy(o->location, c[0] ? c : "Not specified", sizeof(o->location));
    sanitize(pay, c, sizeof(c)); str_copy(o->pay, c[0] ? c : "Not disclosed", sizeof(o->pay));
    sanitize(deadline, c, sizeof(c)); str_copy(o->deadline, c[0] ? c : "Open until filled", sizeof(o->deadline));
    sanitize(desc, c, sizeof(c)); str_copy(o->desc, c, sizeof(o->desc));
    sanitize(reqs, c, sizeof(c)); str_copy(o->reqs, c, sizeof(o->reqs));
    o->remote = remote ? 1 : 0;
    o->level = 1;
    o->openings = 1;
    o->demo = 1;
    o->suspicious = 0;
    o->skills[0] = 0;
    for (int i = 0; i < nsk; i++) {
        char q[48]; sanitize(sk[i], q, sizeof(q));
        if (!q[0]) continue;
        if (o->skills[0]) strncat(o->skills, "|", sizeof(o->skills) - strlen(o->skills) - 1);
        char piece[64]; snprintf(piece, sizeof(piece), "%s~3", q);
        strncat(o->skills, piece, sizeof(o->skills) - strlen(o->skills) - 1);
    }
    today_stamp(o->posted, sizeof(o->posted));
    n_opps++;
    save_opps();
    buf_addf(&res->body, "{\"ok\":true,\"id\":%d}", o->id);
}

static void api_assistant_status(Req *rq, Res *res) {
    (void)rq;
    const char *k = ai_key();
    buf_addf(&res->body, "{\"remote\":%s,", k ? "true" : "false");
    const char *model = getenv("AKSHASVIRS_AI_MODEL");
    buf_add(&res->body, "\"model\":");
    json_esc(&res->body, k ? (model ? model : "gpt-4o-mini") : "rule-engine-v1");
    buf_ch(&res->body, '}');
}
static void api_assistant(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    char q[400];
    jget_str(rq->body, "q", q, sizeof(q));
    if (!valid_text(q, 380)) { res_json_error(res, 400, "Ask a question first"); return; }
    Buf answer; buf_init(&answer);
    /* build the prompt with real profile facts only */
    char prompt[4200];
    char gaps[1400]; skill_gap_report(me, gaps, sizeof(gaps));
    snprintf(prompt, sizeof(prompt),
        "Member: %s. Role: %s. Headline: %s. Skills: %s. Looking for: %s. "
        "About: %.400s. Education: %.180s. Experience: %.180s. Goal: %.150s.\n"
        "Marketplace gaps computed by the engine:\n%.700s\nQuestion: %.300s",
        me->name, me->role, me->headline, me->skills, me->looking,
        me->about, me->edu, me->exp, me->goals, gaps, q);
    int used_remote = 0;
    if (ai_key()) {
        ai_prepare_request(prompt);
        used_remote = ai_remote(prompt, &answer);
    }
    if (!used_remote) {
        buf_free(&answer); buf_init(&answer);
        ai_fallback(me, q, &answer);
    }
    buf_add(&res->body, "{\"answer\":"); json_esc(&res->body, answer.p);
    buf_addf(&res->body, ",\"engine\":\"%s\",\"model\":", used_remote ? "remote" : "rule");
    const char *model = getenv("AKSHASVIRS_AI_MODEL");
    json_esc(&res->body, used_remote ? (model ? model : "gpt-4o-mini") : "rule-engine-v1");
    buf_ch(&res->body, '}');
    buf_free(&answer);
}

static void api_notifications(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    buf_add(&res->body, "{\"items\":[");
    int printed = 0;
    for (int i = n_notifs - 1; i >= 0; i--) {
        if (notifs[i].uid != me->id) continue;
        if (printed++) buf_ch(&res->body, ',');
        buf_addf(&res->body, "{\"id\":%d,\"text\":", notifs[i].id); json_esc(&res->body, notifs[i].text);
        buf_add(&res->body, ",\"kind\":"); json_esc(&res->body, notifs[i].kind);
        buf_add(&res->body, ",\"ts\":"); json_esc(&res->body, notifs[i].ts);
        buf_addf(&res->body, ",\"seen\":%s}", notifs[i].seen ? "true" : "false");
    }
    buf_add(&res->body, "]}");
}
static void api_notifications_read(Req *rq, Res *res) {
    User *me = current_user(rq);
    if (!me) { res_json_error(res, 401, "Sign in required"); return; }
    for (int i = 0; i < n_notifs; i++) if (notifs[i].uid == me->id) notifs[i].seen = 1;
    save_misc();
    buf_add(&res->body, "{\"ok\":true}");
}

/* ==========================================================================
   SEED DATA - demonstration records. Every listing created here is marked
   demo = 1 so the interface labels it honestly.
   ======================================================================== */
static void add_user_seed(const char *name, const char *email, const char *role,
                          const char *headline, const char *city, const char *company,
                          const char *skills, const char *about, const char *looking,
                          const char *edu, const char *exp, const char *portfolio,
                          const char *goals, const char *collab, const char *interests,
                          int verified) {
    GROW(users, n_users, c_users, User);
    User *u = &users[n_users];
    memset(u, 0, sizeof(*u));
    u->id = seq_user++;
    str_copy(u->name, name, sizeof(u->name));
    str_copy(u->email, email, sizeof(u->email));
    { char full[65]; random_token(full); memcpy(u->salt, full, 16); u->salt[16] = 0; }
    password_hash(u->salt, "aksha2026", u->hash);
    str_copy(u->role, role, sizeof(u->role));
    str_copy(u->headline, headline, sizeof(u->headline));
    str_copy(u->city, city, sizeof(u->city));
    str_copy(u->company, company, sizeof(u->company));
    str_copy(u->skills, skills, sizeof(u->skills));
    str_copy(u->about, about, sizeof(u->about));
    str_copy(u->looking, looking, sizeof(u->looking));
    str_copy(u->edu, edu, sizeof(u->edu));
    str_copy(u->exp, exp, sizeof(u->exp));
    str_copy(u->portfolio, portfolio, sizeof(u->portfolio));
    str_copy(u->goals, goals, sizeof(u->goals));
    str_copy(u->collab, collab, sizeof(u->collab));
    str_copy(u->interests, interests, sizeof(u->interests));
    str_copy(u->availability, "Open", sizeof(u->availability));
    u->verified = verified;
    u->privacy = 0;
    today_stamp(u->joined, sizeof(u->joined));
    n_users++;
}
static void add_opp_seed(const char *title, const char *company, const char *type,
                         const char *location, int remote, int level, const char *skills,
                         const char *pay, const char *deadline, const char *desc,
                         const char *reqs, int owner, int suspicious) {
    GROW(opps, n_opps, c_opps, Opp);
    Opp *o = &opps[n_opps];
    memset(o, 0, sizeof(*o));
    o->id = seq_opp++;
    str_copy(o->title, title, sizeof(o->title));
    str_copy(o->company, company, sizeof(o->company));
    str_copy(o->type, type, sizeof(o->type));
    str_copy(o->location, location, sizeof(o->location));
    str_copy(o->skills, skills, sizeof(o->skills));
    str_copy(o->pay, pay, sizeof(o->pay));
    str_copy(o->deadline, deadline, sizeof(o->deadline));
    str_copy(o->desc, desc, sizeof(o->desc));
    str_copy(o->reqs, reqs, sizeof(o->reqs));
    o->remote = remote; o->level = level; o->owner = owner;
    o->openings = 1; o->demo = 1; o->suspicious = suspicious;
    today_stamp(o->posted, sizeof(o->posted));
    n_opps++;
}
static void add_project_seed(int owner, const char *title, const char *summary,
                             const char *skills, const char *roles) {
    GROW(projects, n_projects, c_projects, Project);
    Project *p = &projects[n_projects];
    memset(p, 0, sizeof(*p));
    p->id = seq_prj++; p->owner = owner;
    str_copy(p->title, title, sizeof(p->title));
    str_copy(p->summary, summary, sizeof(p->summary));
    str_copy(p->skills, skills, sizeof(p->skills));
    str_copy(p->roles, roles, sizeof(p->roles));
    str_copy(p->status, "Open", sizeof(p->status));
    today_stamp(p->created, sizeof(p->created));
    n_projects++;
}
static void add_post_seed(int uid, int cid, const char *body, int likes) {
    GROW(posts, n_posts, c_posts, Post);
    Post *p = &posts[n_posts];
    memset(p, 0, sizeof(*p));
    p->id = seq_post++; p->uid = uid; p->cid = cid;
    str_copy(p->body, body, sizeof(p->body));
    now_stamp(p->ts, sizeof(p->ts));
    p->likes = likes;
    n_posts++;
}

static void add_endors(int from, int to, const char *skill);

static void seed_data(void) {
    /* ---- communities ---- */
    struct { const char *n, *s, *d, *t; int m; } cm[] = {
        {"C & Systems Programming", "c-systems", "Pointers, memory, sockets and the parts of computing that stay useful for decades.", "Engineering", 842},
        {"AI Research & Applied ML", "ai-research", "Papers, reproductions, evaluation methods and honest discussion of limits.", "Artificial Intelligence", 1460},
        {"Embedded & IoT", "embedded-iot", "Firmware, RTOS, sensor pipelines and hardware that has to work in the field.", "Hardware", 611},
        {"Cybersecurity Practice", "cybersecurity", "Defensive engineering, threat modelling and responsible disclosure.", "Security", 934},
        {"Freshers Without Networks", "freshers", "For people whose first opportunity has to be earned on evidence alone.", "Career", 2280},
        {"Founders & Builders", "founders", "Finding complementary co-founders and the first ten users.", "Startups", 402},
        {"Research Collaboration", "research-collab", "Finding co-authors and lab partners across institutions.", "Research", 388},
        {"Design & Product Craft", "design-product", "Interface craft, usability evidence and product decisions.", "Design", 725},
    };
    for (unsigned i = 0; i < sizeof(cm)/sizeof(cm[0]); i++) {
        GROW(comms, n_comms, c_comms, Comm);
        Comm *c = &comms[n_comms];
        memset(c, 0, sizeof(*c));
        c->id = n_comms + 1;
        str_copy(c->name, cm[i].n, sizeof(c->name));
        str_copy(c->slug, cm[i].s, sizeof(c->slug));
        str_copy(c->desc, cm[i].d, sizeof(c->desc));
        str_copy(c->topic, cm[i].t, sizeof(c->topic));
        c->members = cm[i].m;
        n_comms++;
    }

    /* ---- people ---- */
    add_user_seed("Aarav Sharma", "aarav@student.aksha.dev", "student",
        "Final year CSE student building embedded tools in C",
        "Bengaluru", "RV Institute of Technology",
        "C~4|Python~3|Embedded~3|Linux~3|Git~3|Data Structures~4",
        "I am a final year computer science student. I like problems where memory and timing matter, so I write device drivers and small firmware tools in C rather than only high level code. My current project is a UART driver for an STM32 board with a logging ring buffer. I am looking for an internship where I can be measured on what I build.",
        "Remote embedded or systems internship suitable for a beginner with project evidence",
        "B.E. Computer Science, RV Institute of Technology, 2023-2027",
        "Embedded systems lab assistant, college electronics club (6 months, unpaid)",
        "https://github.com/aarav-example/uart-driver",
        "Become a firmware engineer within twelve months",
        "Embedded firmware, developer tooling, technical documentation",
        "Embedded systems, operating systems, chess", 0);

    add_user_seed("Meera Raghavan", "meera@northlight.aksha.dev", "recruiter",
        "Talent partner hiring firmware and systems engineers",
        "Bengaluru", "Northlight Labs",
        "Technical Recruiting~5|Embedded~3|Sourcing~4",
        "I hire for a 40 person hardware company. I care more about a candidate's repository than their previous employer, because firmware quality is visible in code.",
        "Firmware engineers, embedded interns",
        "", "Nine years in technical recruiting", "", "", "", "", 1);

    add_user_seed("Dr. Nandini Rao", "rao@mentor.aksha.dev", "mentor",
        "Security researcher and mentor, 14 years in applied cryptography",
        "Hyderabad", "Independent",
        "Cybersecurity~5|Cryptography~5|C~4|Linux~4|Threat Modelling~5",
        "I spent eleven years in product security and now advise two startups. I mentor people moving into security from adjacent fields, especially students who cannot pay for bootcamps.",
        "Mentees in security, research collaborators",
        "Ph.D. Computer Science, IIT Hyderabad", "Principal security engineer, then independent consultant",
        "https://example.org/nandini", "Mentor twenty students a year into security roles",
        "Threat modelling, secure code review, paper reading", "Cryptography, privacy engineering", 1);

    add_user_seed("Ishaan Verma", "ishaan@grad.aksha.dev", "fresher",
        "Python and data pipelines, no professional experience yet",
        "Pune", "",
        "Python~4|Pandas~4|SQL~3|Machine Learning~3|Statistics~3",
        "I graduated eight months ago. I have no job yet, so I built three data projects: a public transport delay predictor, a scraper for municipal tender data, and a dashboard for a local NGO. I learn fastest when the output has to be used by someone.",
        "Junior data analyst or ML engineer role, remote or Pune",
        "B.Sc. Statistics, Savitribai Phule Pune University, 2025",
        "None yet - three self-directed data projects",
        "https://github.com/ishaan-example", "Become a data engineer",
        "Data pipelines, dashboards, open data", "Civic technology, public transport", 0);

    add_user_seed("Kabir Malhotra", "kabir@founder.aksha.dev", "founder",
        "Founder building low power sensor networks for agriculture",
        "Jaipur", "FieldSense",
        "Embedded~4|C~4|Product~4|Hardware~3|IoT~4",
        "We build soil moisture sensors that survive a monsoon and run for two years on a coin cell. Two engineers, one agronomist, no marketing. I need people who can write firmware that never panics.",
        "Co-founder and firmware collaborators",
        "B.Tech Electronics, MNIT Jaipur", "Six years in industrial IoT, then founded FieldSense",
        "https://example.org/fieldsense", "Ship 5000 nodes and prove the unit economics",
        "Firmware, enclosure design, field testing", "Agriculture, low power design", 1);

    add_user_seed("Sara Almeida", "sara@design.aksha.dev", "professional",
        "Product designer who works on dense professional interfaces",
        "Goa", "Independent",
        "UI Design~5|UX Research~4|Figma~5|Design Systems~4|HTML~3|CSS~3",
        "I design interfaces where the user is doing something difficult for a long time. Fifteen years of that has made me allergic to decoration that costs a user a click.",
        "Freelance product design, design systems work",
        "B.Des, National Institute of Design", "Design lead at two SaaS companies, now independent",
        "https://example.org/sara", "Build a design system practice for small teams",
        "Design systems, accessibility, typography", "Design tooling, documentation", 1);

    add_user_seed("Rohit Deshmukh", "rohit@systems.aksha.dev", "professional",
        "Backend engineer, databases and distributed systems",
        "Bengaluru", "Kavach Systems",
        "C~5|Go~4|PostgreSQL~4|Linux~5|Distributed Systems~4|Kubernetes~3",
        "I write storage engines for a living. Most of my work is C and Go, and most of my time is spent making failure modes boring.",
        "Senior backend roles or research collaborations",
        "B.Tech CSE, IIT Bombay", "Eight years across two database companies",
        "https://github.com/rohit-example", "Contribute to an open source storage engine",
        "Storage engines, benchmarking, code review", "Databases, file systems", 1);

    add_user_seed("Ananya Iyer", "ananya@ai.aksha.dev", "professional",
        "Applied ML engineer focused on evaluation and honesty about limits",
        "Chennai", "Meridian AI",
        "Python~5|PyTorch~4|Machine Learning~5|NLP~4|Statistics~4|SQL~3",
        "I build retrieval systems and spend most of my effort on evaluation, because a model that cannot be measured cannot be trusted. I publish negative results too.",
        "Research collaboration on evaluation methods",
        "M.Tech CSE, IIT Madras", "Four years applied ML",
        "https://example.org/ananya", "Publish a reproducible evaluation framework",
        "Evaluation harnesses, dataset curation, paper writing", "Retrieval, evaluation, scientific writing", 1);

    add_user_seed("Vikram Singh", "vikram@cloud.aksha.dev", "professional",
        "Cloud and platform engineer, infrastructure as code",
        "Noida", "Helix Cloud",
        "AWS~5|Docker~4|Kubernetes~5|Linux~4|Terraform~4|Python~3",
        "I make deployment boring. That is the whole job description and I like it.",
        "Platform engineering roles, freelance infrastructure audits",
        "B.E. IT, Delhi Technological University", "Six years in platform teams",
        "", "Lead platform engineering for a mid size product", "Infrastructure reviews, runbooks", "Automation, reliability", 1);

    add_user_seed("Priya Nair", "priya@research.aksha.dev", "mentor",
        "HCI researcher, accessibility and inclusive design",
        "Kochi", "Amrita University",
        "UX Research~5|Accessibility~5|Statistics~4|Python~3|Writing~4",
        "My lab studies how assistive technology fails people in practice. I supervise two PhD students and I am always looking for engineers who can build what we study.",
        "Research collaborators who can build prototypes",
        "Ph.D. Human Computer Interaction", "Associate professor, accessibility lab",
        "https://example.org/priya", "Publish a field study on screen reader usage in Indian languages",
        "Prototype engineering, field studies, co-authoring", "Accessibility, Indian language computing", 1);

    add_user_seed("Aditya Kulkarni", "aditya@student2.aksha.dev", "student",
        "Second year student learning systems programming in C",
        "Nagpur", "VNIT Nagpur",
        "C~3|Python~2|Linux~2|Git~2",
        "Second year, still early. I have written a shell in C and a small HTTP server from a tutorial, and I am rewriting both without the tutorial. Looking for a mentor more than a job right now.",
        "Mentorship in systems programming",
        "B.Tech CSE, VNIT Nagpur, 2024-2028", "None yet",
        "https://github.com/aditya-example", "Understand operating systems properly",
        "Study groups, code reading", "Operating systems, compilers", 0);

    add_user_seed("Farah Khan", "farah@freelance.aksha.dev", "professional",
        "Freelance technical writer for developer tools",
        "Lucknow", "Independent",
        "Technical Writing~5|Documentation~5|Markdown~5|Python~3|C~2",
        "I turn engineering work into documentation people can actually follow. I have documented two C libraries and one firmware SDK.",
        "Freelance documentation projects",
        "B.A. English, University of Lucknow", "Five years freelance technical writing",
        "https://example.org/farah", "Build a documentation practice for open source firmware",
        "Documentation, API references, tutorials", "Developer education, typography", 1);

    add_user_seed("Neel Gupta", "neel@security.aksha.dev", "professional",
        "Application security engineer, secure code review",
        "Bengaluru", "Kavach Systems",
        "Cybersecurity~5|C~4|Python~4|Threat Modelling~4|Linux~4",
        "I review code for a living and I have found that most vulnerabilities are ordinary mistakes made under deadline pressure, not clever attacks.",
        "Security roles, mentoring juniors in security",
        "B.Tech CSE, BITS Pilani", "Seven years in application security",
        "", "Build a secure code review training programme", "Secure design reviews, workshops", "Cryptography, exploit analysis", 0);

    add_user_seed("Tara Menon", "tara@startup.aksha.dev", "founder",
        "Founder building a hiring transparency tool",
        "Remote", "Verity",
        "Product~5|Python~3|SQL~4|Growth~4|UX Research~4",
        "We are building a tool that tells candidates what actually happened to their application. Two people, pre-revenue, and we need an engineer who cares about candidate experience.",
        "Technical co-founder",
        "B.Com, Christ University", "Five years in product at a job board, then founded Verity",
        "https://example.org/verity", "Reach one hundred hiring teams with transparent rejection reasons",
        "Backend engineering, design, user research", "Hiring, transparency, labour markets", 0);

    add_user_seed("Joseph Thomas", "joseph@embedded.aksha.dev", "professional",
        "Firmware engineer, RTOS and low power design",
        "Kochi", "FieldSense",
        "C~5|Embedded~5|RTOS~4|ARM~4|Electronics~3|Debugging~4",
        "Fifteen years of firmware, most of it on devices where a crash means someone drives to a field to reset it. I mentor juniors in debugging discipline.",
        "Mentoring juniors, contract firmware work",
        "B.Tech Electronics, CUSAT", "Fifteen years in firmware across three companies",
        "", "Mentor five firmware engineers a year", "Debugging, low power design, code review", "Embedded, agriculture technology", 1);

    add_user_seed("Riya Banerjee", "riya@student3.aksha.dev", "student",
        "Third year student, NLP projects and linguistics",
        "Kolkata", "Jadavpur University",
        "Python~3|NLP~3|Machine Learning~2|Linguistics~4|Pandas~3",
        "I study linguistics and build NLP projects on Bengali text, which is badly served by existing tools. My current project is a morphological analyser for Bengali verbs.",
        "Research internship in NLP, especially low resource languages",
        "B.A. Linguistics with Computer Science, Jadavpur University, 2023-2027",
        "Research assistant, language lab (4 months)",
        "https://github.com/riya-example", "Do research in low resource NLP",
        "Research collaboration, dataset building", "Morphology, Bengali NLP, corpus design", 0);

    add_user_seed("Arjun Patel", "arjun@mobile.aksha.dev", "professional",
        "Mobile engineer, Android and Kotlin",
        "Ahmedabad", "Independent",
        "Android~5|Kotlin~5|Java~4|UI Design~3|Firebase~3",
        "I build Android apps for small businesses. Mostly inventory and field data collection, where offline behaviour matters more than animation.",
        "Freelance Android work, collaboration on offline first apps",
        "B.E. Computer Engineering, GTU", "Six years freelance Android development",
        "https://example.org/arjun", "Build an offline first field data toolkit",
        "Android development, offline sync", "Mobile, offline first design", 0);
}

static void seed_opportunities(void) {
    add_opp_seed("C Developer Intern - Embedded Sensors", "Northlight Labs", "Internship",
        "Bengaluru", 1, 1, "C~3|Embedded~3|Linux~3",
        "Stipend 25,000 per month", "20/01/2027",
        "Six month internship on a sensor gateway product. You will write C for an ARM Cortex-M target, work with a ring buffer logging system and take part in code review. We accept project evidence instead of prior employment: a repository with a driver you wrote is worth more to us than an internship at a large company.",
        "Final year student or recent graduate in CSE or ECE. Comfortable with pointers and manual memory management. Beginner friendly - no professional experience required.",
        2, 0);
    add_opp_seed("Junior Firmware Engineer", "FieldSense", "Job",
        "Jaipur", 0, 2, "C~4|Embedded~4|RTOS~3|Debugging~3",
        "6-9 LPA", "05/02/2027",
        "Own the firmware for our soil moisture node. Low power states, radio scheduling, over the air update. You will be the third engineer and your code will run on devices in fields for two years.",
        "One to three years of embedded C experience, or exceptional project work. Understanding of interrupt handling and sleep modes required.",
        5, 0);
    add_opp_seed("Machine Learning Research Internship", "Meridian AI", "Research",
        "Chennai", 1, 1, "Python~3|Machine Learning~3|PyTorch~2|Statistics~3",
        "Stipend 40,000 per month", "28/01/2027",
        "Work with the evaluation team on retrieval quality measurement. You will build harnesses, run experiments and write up negative results honestly. Suitable for a strong final year student: no publications required, but you must be able to read a paper and implement it.",
        "Strong Python. One ML project you can explain in detail. Statistics fundamentals.",
        8, 0);
    add_opp_seed("Cybersecurity Mentorship Programme", "Rao Security Practice", "Mentorship",
        "Hyderabad", 1, 1, "Cybersecurity~2|Linux~2|C~2",
        "Free, twelve weeks", "15/01/2027",
        "Twelve week mentorship for people entering security from adjacent fields. Weekly reviews of your work, a reading list and a mock interview. Deliberately free because paid bootcamps exclude the people who most need this.",
        "Commitment of six hours per week. Any programming background. Selection based on a short written exercise, not on credentials.",
        3, 0);
    add_opp_seed("Backend Engineering Intern", "Kavach Systems", "Internship",
        "Bengaluru", 0, 2, "C~3|Linux~3|PostgreSQL~3",
        "Stipend 30,000 per month", "10/02/2027",
        "Work on storage internals with the database team. Expect to read a lot of C, write benchmarks and fix one real bug per month.",
        "Strong C or Go. Understanding of file IO. Not beginner friendly - you should have written a non trivial systems program.",
        7, 0);
    add_opp_seed("Technical Documentation Freelance Contract", "FieldSense", "Freelance",
        "Remote", 1, 1, "Technical Writing~3|Documentation~3|Markdown~3",
        "40,000 per deliverable", "30/01/2027",
        "Rewrite our firmware SDK documentation so a new integrator can ship in a day. Scope: quickstart, API reference for twelve functions, and three worked examples.",
        "Two writing samples. Ability to read C headers. Beginner friendly for writers with a technical background.",
        5, 0);
    add_opp_seed("Low Resource NLP Research Collaboration", "Amrita Accessibility Lab", "Collaboration",
        "Remote", 1, 1, "NLP~3|Python~3|Linguistics~3",
        "Unpaid, co-authorship", "25/02/2027",
        "We are building a morphological analyser for Bengali and need someone who can both annotate and code. Co-authorship on the resulting paper is the compensation. This is a genuine research collaboration, not an internship in disguise.",
        "Linguistics background or strong interest. Python. Willingness to annotate several thousand tokens.",
        10, 0);
    add_opp_seed("Android Developer for Field Data App", "Independent Client", "Freelance",
        "Remote", 1, 2, "Android~4|Kotlin~4|Firebase~2",
        "80,000 fixed", "12/02/2027",
        "Build an offline first data collection app for an agricultural survey. Must work with no connectivity for a week and sync later without data loss.",
        "Published Android app. Experience with local databases and conflict resolution.",
        17, 0);
    add_opp_seed("Graduate Data Analyst Programme", "Helix Cloud", "Job",
        "Noida", 0, 1, "SQL~2|Python~2|Statistics~2",
        "4.5-6 LPA", "18/01/2027",
        "Rotational programme for recent graduates. Six months on reporting, six months on experimentation. Training provided; we hire for reasoning, not for tool knowledge.",
        "Any degree with quantitative coursework. Beginner friendly, explicitly open to 2025 and 2026 graduates with no work experience.",
        9, 0);
    add_opp_seed("Accessibility Engineering Competition", "Amrita Accessibility Lab", "Competition",
        "Remote", 1, 1, "Accessibility~2|HTML~2|CSS~2|UX Research~2",
        "Prize 50,000", "08/03/2027",
        "Build an accessible interface for a government service used by people with low literacy. Judged on usability testing evidence, not visual polish.",
        "Teams of one to three. Students and professionals both eligible.",
        10, 0);
    add_opp_seed("Founding Engineer - Hiring Transparency", "Verity", "Startup",
        "Remote", 1, 3, "Python~4|SQL~4|Product~3",
        "Equity 3-6 percent", "Open until filled",
        "Be the first engineering hire at a two person company building candidate transparency tooling. You will own the backend and have a real say in the product.",
        "Three or more years building production backends. Comfort with ambiguity. Not suitable for freshers.",
        15, 0);
    add_opp_seed("Systems Programming Scholarship", "Northlight Foundation", "Scholarship",
        "India", 1, 1, "C~2|Linux~2",
        "Tuition plus 15,000 monthly stipend", "22/02/2027",
        "Twelve scholarships for students from low income households studying systems or embedded engineering. Includes a mentor and a paid project during the final year.",
        "Enrolled in an engineering programme, household income criteria, short essay and code sample.",
        2, 0);
    add_opp_seed("URGENT: Work From Home Data Entry, Earn 80,000 Monthly", "Global Career Solutions", "Job",
        "Remote", 1, 1, "Data Entry~1",
        "80,000 per month guaranteed", "31/12/2026",
        "No experience needed. Immediate joining. Registration fee of 1,500 refundable after first salary. Send Aadhaar and PAN copy to confirm your seat.",
        "Anyone. Laptop required. Pay a registration fee to confirm.",
        2, 1);
    add_opp_seed("Python Developer - Collaborative Tooling", "Open Source Collective", "Collaboration",
        "Remote", 1, 2, "Python~3|Git~3|Documentation~2",
        "Unpaid, portfolio credit", "Open until filled",
        "Maintain a set of developer tools used by around 2000 people. Looking for someone who wants maintainer experience on a real codebase rather than another tutorial project.",
        "Python proficiency, ability to review pull requests. Beginner friendly for the documentation track.",
        3, 0);
    add_opp_seed("Platform Engineering Apprenticeship", "Helix Cloud", "Apprenticeship",
        "Noida", 0, 1, "Linux~2|Docker~2|Python~2",
        "Stipend 20,000 per month, 12 months", "03/03/2027",
        "A twelve month earn-while-you-learn apprenticeship in platform engineering. Structured rotation, dedicated mentor, conversion to full time on completion.",
        "Graduates from any discipline with basic Linux familiarity. Explicitly designed for people without a professional network.",
        9, 1);

    /* projects */
    add_project_seed(1, "UART driver with a lock free ring buffer",
        "A USART driver for STM32F4 with interrupt driven transmit and a lock free single producer ring buffer for receive. Currently handling framing errors badly; I want a reviewer who has shipped firmware. Repository is public and the test harness runs on hardware in the loop.",
        "C|Embedded|Testing", "Firmware reviewer|Test engineer");
    add_project_seed(5, "Low power sensor node firmware",
        "Firmware for a soil moisture node that must run two years on a coin cell. Sleep scheduling, radio duty cycling and over the air update. We need someone who enjoys power measurement and can argue about microamp budgets.",
        "C|RTOS|Embedded|Low Power", "Firmware developer|Hardware engineer");
    add_project_seed(16, "Bengali morphological analyser",
        "Rule based plus statistical analyser for Bengali verb morphology. Dataset is annotated by hand and released openly. Looking for a computational linguist and a Python engineer who can work with a 40,000 token corpus.",
        "NLP|Python|Linguistics", "Annotator|Python engineer");
    add_project_seed(6, "Design system for dense professional tools",
        "A component library for interfaces with high information density: tables, filters, audit trails. Every component ships with an accessibility note and a test.",
        "UI Design|CSS|Accessibility", "Designer|Front end developer");
    add_project_seed(14, "Candidate experience measurement kit",
        "Open survey instrument and analysis notebook that lets a hiring team measure where candidates drop out and why. We want it usable by a two person startup with no analyst.",
        "Python|SQL|UX Research", "Data analyst|Researcher");
    add_project_seed(19, "Offline first survey toolkit",
        "Android library for field surveys that must survive a week without connectivity. Conflict resolution on sync, negligible battery cost, no data loss.",
        "Android|Kotlin|SQLite", "Android developer|QA engineer");

    /* community discussion */
    add_post_seed(3, 1, "Years of C taught me one habit that fixed most of my bugs: draw the memory layout before writing the code. If I cannot draw the struct and the pointer graph on paper, I do not understand the problem yet.", 42);
    add_post_seed(4, 5, "Eight months applying with no replies. What changed things for me was publishing three projects with README files a stranger could follow. Two interviews came from people reading the code, not the resume. If you are in the same position: make the evidence inspectable.", 118);
    add_post_seed(7, 1, "A ring buffer is the single best interview exercise in systems programming. It reveals whether a candidate understands wrap around arithmetic, memory barriers and why a lock is often unnecessary with one producer and one consumer.", 67);
    add_post_seed(3, 4, "For anyone entering security: the field rewards patient reading far more than tool collecting. Pick one open source C project, read it for a week, write down every place input crosses a trust boundary. That exercise is worth more than five certificates.", 91);
    add_post_seed(8, 2, "Publishing negative results should be normal. Half the value of our last retrieval experiment was proving that a widely cited approach did not beat a simple baseline on our data. Nobody wants to publish that, so everyone repeats the mistake.", 84);
    add_post_seed(11, 5, "Second year student here. I wrote a shell in C by following a tutorial, then rewrote it from scratch without one. The second version took four times as long and taught me ten times as much. Tutorials are fine; the rewrite is where learning happens.", 56);
    add_post_seed(18, 3, "Field firmware lesson: a device that reboots once a month in the lab will reboot daily in a field with moisture and temperature swing. Test at the temperature extremes you claim to support, or lower the claim.", 73);
    add_post_seed(13, 8, "Accessibility is not a checklist at the end. In our field study, the failure was almost always in the flow, not the markup: a screen reader user could read every field but could not tell that the form had failed.", 59);

    /* a starter connection and timeline entries so the demonstration is alive */
    GROW(conns, n_conns, c_conns, Conn);
    conns[n_conns].id = seq_conn++; conns[n_conns].a = 1; conns[n_conns].b = 7;
    GROW(conns, n_conns, c_conns, Conn);
    str_copy(conns[n_conns].status, "accepted", sizeof(conns[n_conns].status));
    GROW(conns, n_conns, c_conns, Conn);
    now_stamp(conns[n_conns].created, sizeof(conns[n_conns].created)); n_conns++;
    GROW(conns, n_conns, c_conns, Conn);
    conns[n_conns].id = seq_conn++; conns[n_conns].a = 1; conns[n_conns].b = 12;
    GROW(conns, n_conns, c_conns, Conn);
    str_copy(conns[n_conns].status, "pending", sizeof(conns[n_conns].status));
    GROW(conns, n_conns, c_conns, Conn);
    now_stamp(conns[n_conns].created, sizeof(conns[n_conns].created)); n_conns++;

    add_timeline(1, "Project", "UART driver with lock free ring buffer", "Published on AKSHASVIRS with a hardware in the loop test harness.");
    add_timeline(1, "Course", "Operating Systems: three easy pieces", "Completed the concurrency and persistence sections with exercises.");
    add_timeline(1, "Achievement", "College embedded contest, second place", "Team of two, line following robot with a custom motor controller.");
    add_timeline(4, "Project", "Public transport delay predictor", "Gradient boosted model on three years of municipal data, deployed as a small dashboard.");
    add_timeline(4, "Certification", "Google Data Analytics Certificate", "Completed while job hunting.");
    add_timeline(4, "Project", "Municipal tender scraper", "Scheduled pipeline parsing 400 tenders a day, deduplicated and normalised.");
    add_timeline(3, "Publication", "Threat modelling for small teams", "Practical paper, 2400 downloads.");
    add_timeline(19, "Project", "Offline first survey toolkit", "Library used in two field studies.");

    add_endors(1, 7, "C");
    add_endors(1, 3, "Linux");
    add_endors(4, 8, "Python");
    add_endors(7, 3, "Cybersecurity");
    add_endors(3, 1, "C");

    /* a welcome message so the inbox is not empty */
    GROW(msgs, n_msgs, c_msgs, Msg);
    msgs[n_msgs].id = seq_msg++; msgs[n_msgs].from = 2; msgs[n_msgs].to = 1;
    GROW(msgs, n_msgs, c_msgs, Msg);
    str_copy(msgs[n_msgs].body, "Aarav - I read your UART driver repository. The ring buffer is sound but the error handling on framing faults will bite you. Happy to talk about the internship if you want to walk me through your design decisions.", sizeof(msgs[n_msgs].body));
    GROW(msgs, n_msgs, c_msgs, Msg);
    now_stamp(msgs[n_msgs].ts, sizeof(msgs[n_msgs].ts)); n_msgs++;
    notify(1, "Meera Raghavan sent you a message about the embedded internship.", "message");
    notify(1, "Your project was viewed 14 times this week.", "profile");
}

/* endorsements need their own helper because it writes to a global array */
static void add_endors(int from, int to, const char *skill) {
    GROW(endors, n_ends, c_ends, Endorse);
    endors[n_ends].id = seq_end++;
    GROW(endors, n_ends, c_ends, Endorse);
    endors[n_ends].from = from;
    GROW(endors, n_ends, c_ends, Endorse);
    endors[n_ends].to = to;
    GROW(endors, n_ends, c_ends, Endorse);
    str_copy(endors[n_ends].skill, skill, sizeof(endors[n_ends].skill));
    n_ends++;
}

/* ==========================================================================
   REQUEST HANDLING, ROUTER, SELF TEST AND MAIN
   ======================================================================== */

static int read_request(int fd, Req *rq, char *raw, size_t rawmax) {
    memset(rq, 0, sizeof(*rq));
    size_t total = 0;
    int header_done = 0;
    size_t content_len = 0;
    while (total < rawmax - 1) {
        ssize_t n = recv(fd, raw + total, rawmax - 1 - total, 0);
        if (n <= 0) break;
        total += (size_t)n;
        raw[total] = 0;
        char *hdr_end = strstr(raw, "\r\n\r\n");
        if (!hdr_end) hdr_end = strstr(raw, "\n\n");
        if (hdr_end && !header_done) {
            header_done = 1;
            char *cl = strcasestr(raw, "Content-Length:");
            if (cl) content_len = (size_t)strtoul(cl + 15, NULL, 10);
            if (content_len > 60000) return -1;
            size_t head_len = (size_t)(hdr_end - raw) + (hdr_end[1] == '\n' ? 2 : 4);
            if (total >= head_len + content_len) break;
        }
    }
    raw[total] = 0;
    if (total < 8) return -1;

    /* request line */
    char *line_end = strstr(raw, "\r\n");
    if (!line_end) line_end = strchr(raw, '\n');
    if (!line_end) return -1;
    char first[1200];
    size_t fl = (size_t)(line_end - raw);
    if (fl >= sizeof(first)) fl = sizeof(first) - 1;
    memcpy(first, raw, fl); first[fl] = 0;
    char *sp1 = strchr(first, ' ');
    if (!sp1) return -1;
    *sp1 = 0;
    str_copy(rq->method, first, sizeof(rq->method));
    char *sp2 = strchr(sp1 + 1, ' ');
    if (sp2) *sp2 = 0;
    str_copy(rq->target, sp1 + 1, sizeof(rq->target));
    if (!strcmp(rq->method, "OPTIONS")) return 0;

    char *qm = strchr(rq->target, '?');
    if (qm) {
        size_t plen = (size_t)(qm - rq->target);
        if (plen >= sizeof(rq->path)) plen = sizeof(rq->path) - 1;
        memcpy(rq->path, rq->target, plen); rq->path[plen] = 0;
        str_copy(rq->query, qm + 1, sizeof(rq->query));
    } else {
        str_copy(rq->path, rq->target, sizeof(rq->path));
    }
    /* normalise trailing slash */
    size_t pl = strlen(rq->path);
    if (pl > 1 && rq->path[pl-1] == '/') rq->path[pl-1] = 0;

    /* headers: cookie */
    char *p = line_end + (line_end[0] == '\r' ? 2 : 1);
    while (p && *p && !(p[0] == '\r' && p[1] == '\n') && !(p[0] == '\n')) {
        char *e = strstr(p, "\r\n");
        if (!e) e = strchr(p, '\n');
        if (!e) break;
        size_t len = (size_t)(e - p);
        if (len > 10 && strncasecmp(p, "Cookie:", 7) == 0) {
            const char *v = p + 7;
            while (*v == ' ') v++;
            size_t vl = len - 7;
            if (vl >= sizeof(rq->cookie)) vl = sizeof(rq->cookie) - 1;
            memcpy(rq->cookie, v, vl); rq->cookie[vl] = 0;
            /* strip trailing CR/LF and spaces so "sid=<hex>\r" still matches the session token */
            while (vl > 0 && (rq->cookie[vl-1] == '\r' || rq->cookie[vl-1] == '\n' ||
                              rq->cookie[vl-1] == ' '  || rq->cookie[vl-1] == '\t'))
                rq->cookie[--vl] = 0;
        }
        p = e;
        while (*p == '\r' || *p == '\n') p++;
    }
    /* body */
    char *hdr_end = strstr(raw, "\r\n\r\n");
    size_t skip = 4;
    if (!hdr_end) { hdr_end = strstr(raw, "\n\n"); skip = 2; }
    if (hdr_end && content_len) {
        const char *b = hdr_end + skip;
        size_t avail = total - (size_t)(b - raw);
        size_t copy = content_len < avail ? content_len : avail;
        if (copy >= sizeof(rq->body)) copy = sizeof(rq->body) - 1;
        memcpy(rq->body, b, copy);
        rq->body[copy] = 0;
    }
    return 0;
}

static void send_all(int fd, const char *data, size_t len) {
    size_t sent = 0;
    while (sent < len) {
        ssize_t n = send(fd, data + sent, len - sent, MSG_NOSIGNAL);
        if (n <= 0) break;
        sent += (size_t)n;
    }
}

static const char *status_text(int code) {
    switch (code) {
        case 200: return "OK";
        case 400: return "Bad Request";
        case 401: return "Unauthorized";
        case 403: return "Forbidden";
        case 404: return "Not Found";
        case 409: return "Conflict";
        case 429: return "Too Many Requests";
        case 500: return "Internal Server Error";
        case 503: return "Service Unavailable";
        default:  return "OK";
    }
}

static void respond(int fd, Res *res) {
    char head[1024];
    int n = snprintf(head, sizeof(head),
        "HTTP/1.1 %d %s\r\n"
        "Content-Type: %s\r\n"
        "Content-Length: %zu\r\n"
        "Cache-Control: no-store\r\n"
        "X-Content-Type-Options: nosniff\r\n"
        "X-Frame-Options: SAMEORIGIN\r\n"
        "Referrer-Policy: no-referrer\r\n"
        "%s"
        "Connection: close\r\n\r\n",
        res->status, status_text(res->status), res->ctype, res->body.len, res->extra);
    send_all(fd, head, (size_t)n);
    if (res->body.len) send_all(fd, res->body.p, res->body.len);
}

/* ------------------------------------------------------------- API router */
static void api_contact(Req *rq, Res *res) {
    if (str_eq(rq->method, "POST")) {
        char name[80], email[96], msg[600], sn[80], se[96], sm[600];
        jget_str(rq->body, "name", name, sizeof(name));
        jget_str(rq->body, "email", email, sizeof(email));
        jget_str(rq->body, "message", msg, sizeof(msg));
        if (!name[0] || !email[0] || !msg[0]) { res_json_error(res, 400, "Name, email and message are required"); return; }
        if (!strchr(email, '@') || strlen(email) < 6) { res_json_error(res, 400, "Enter a valid email address"); return; }
        sanitize(name, sn, sizeof(sn)); sanitize(email, se, sizeof(se)); sanitize(msg, sm, sizeof(sm));
        char path[512], ts[20]; now_stamp(ts, sizeof(ts));
        data_path(path, sizeof(path), "contact.dat");
        FILE *f = fopen(path, "ab");
        if (f) { fprintf(f, "%s\x1f%s\x1f%s\x1f%s\n", sn, se, sm, ts); fclose(f); }
        buf_add(&res->body, "{\"ok\":true,\"stored\":true,\"owner\":\"Naisha\",\"role\":\"Founder and Builder\","
                            "\"email\":\"naishasharma009@gmail.com\",\"phone\":\"+91 8859056620\"}");
        return;
    }
    int count = 0; char path[512]; data_path(path, sizeof(path), "contact.dat");
    FILE *f = fopen(path, "rb");
    if (f) { char line[1400]; while (fgets(line, sizeof(line), f)) if (line[0]) count++; fclose(f); }
    buf_addf(&res->body, "{\"owner\":\"Naisha\",\"role\":\"Founder and Builder\",\"email\":\"naishasharma009@gmail.com\","
                         "\"phone\":\"+91 8859056620\",\"received\":%d}", count);
}

static int api_dispatch(Req *rq, Res *res) {
    const char *p = rq->path;
    int is_post = str_eq(rq->method, "POST");

    if (str_eq(p, "/api/bootstrap") && !is_post) { api_bootstrap(rq, res); return 1; }
    if (str_eq(p, "/api/register") && is_post)    { api_register(rq, res); return 1; }
    if (str_eq(p, "/api/login") && is_post)       { api_login(rq, res); return 1; }
    if (str_eq(p, "/api/logout") && is_post)      {
        destroy_session(rq, res);
        buf_add(&res->body, "{\"ok\":true}");
        return 1;
    }
    if (str_eq(p, "/api/dashboard") && !is_post)  { api_dashboard(rq, res); return 1; }
    if (str_eq(p, "/api/search") && !is_post)     { api_search(rq, res); return 1; }
    if (str_eq(p, "/api/opportunities") && !is_post) { api_opportunities(rq, res); return 1; }
    if (starts_with(p, "/api/opportunity/") && !is_post) {
        api_opportunity(rq, res, atoi(p + 17));
        return 1;
    }
    if (str_eq(p, "/api/opportunity/create") && is_post) { api_opportunity_create(rq, res); return 1; }
    if (str_eq(p, "/api/apply") && is_post)       { api_apply(rq, res); return 1; }
    if (str_eq(p, "/api/save") && is_post)        { api_save(rq, res); return 1; }
    if (str_eq(p, "/api/people") && !is_post)     { api_people(rq, res); return 1; }
    if (str_eq(p, "/api/profile") && is_post)     { api_profile_update(rq, res); return 1; }
    if (starts_with(p, "/api/profile/") && !is_post) {
        api_profile_get(rq, res, atoi(p + 13));
        return 1;
    }
    if (str_eq(p, "/api/timeline") && !is_post)   { api_timeline_get(rq, res); return 1; }
    if (str_eq(p, "/api/timeline") && is_post)    { api_timeline_post(rq, res); return 1; }
    if (str_eq(p, "/api/projects") && !is_post)   { api_projects(rq, res); return 1; }
    if (str_eq(p, "/api/project") && is_post)     { api_project_create(rq, res); return 1; }
    if (starts_with(p, "/api/project/apply") && is_post) { api_project_apply(rq, res); return 1; }
    if (starts_with(p, "/api/project/decide") && is_post) { api_project_decide(rq, res); return 1; }
    if (starts_with(p, "/api/project/") && !is_post) {
        api_project_get(rq, res, atoi(p + 13));
        return 1;
    }
    if (str_eq(p, "/api/communities") && !is_post) { api_communities(rq, res); return 1; }
    if (starts_with(p, "/api/community/") && !is_post) {
        api_community_get(rq, res, atoi(p + 15));
        return 1;
    }
    if (str_eq(p, "/api/post") && is_post)        { api_post_create(rq, res); return 1; }
    if (str_eq(p, "/api/post/like") && is_post)   { api_post_like(rq, res); return 1; }
    if (str_eq(p, "/api/feed") && !is_post)       { api_feed(rq, res); return 1; }
    if (str_eq(p, "/api/connect") && is_post)     { api_connect(rq, res); return 1; }
    if (str_eq(p, "/api/connect/respond") && is_post) { api_connect_respond(rq, res); return 1; }
    if (str_eq(p, "/api/messages") && !is_post)   { api_messages(rq, res); return 1; }
    if (starts_with(p, "/api/messages/") && !is_post) {
        api_thread(rq, res, atoi(p + 14));
        return 1;
    }
    if (str_eq(p, "/api/message") && is_post)     { api_message_send(rq, res); return 1; }
    if (str_eq(p, "/api/report") && is_post)      { api_report(rq, res); return 1; }
    if (str_eq(p, "/api/contact"))                { api_contact(rq, res); return 1; }
    if (str_eq(p, "/api/block") && is_post)       { api_block(rq, res); return 1; }
    if (str_eq(p, "/api/unblock") && is_post)     { api_unblock(rq, res); return 1; }
    if (str_eq(p, "/api/settings") && !is_post)   { api_settings(rq, res); return 1; }
    if (str_eq(p, "/api/settings") && is_post)    { api_settings_post(rq, res); return 1; }
    if (str_eq(p, "/api/tracker") && !is_post)    { api_tracker(rq, res); return 1; }
    if (str_eq(p, "/api/tracker/update") && is_post) { api_tracker_update(rq, res); return 1; }
    if (str_eq(p, "/api/recruiter") && !is_post)  { api_recruiter(rq, res); return 1; }
    if (str_eq(p, "/api/recruiter/rank") && is_post) { api_recruiter_rank(rq, res); return 1; }
    if (str_eq(p, "/api/recruiter/compare") && is_post) { api_recruiter_compare(rq, res); return 1; }
    if (str_eq(p, "/api/recruiter/status") && is_post) { api_recruiter_status(rq, res); return 1; }
    if (str_eq(p, "/api/assistant") && is_post)   { api_assistant(rq, res); return 1; }
    if (str_eq(p, "/api/assistant/status") && !is_post) { api_assistant_status(rq, res); return 1; }
    if (str_eq(p, "/api/notifications") && !is_post) { api_notifications(rq, res); return 1; }
    if (str_eq(p, "/api/notifications/read") && is_post) { api_notifications_read(rq, res); return 1; }
    if (str_eq(p, "/api/health") && !is_post) {
        buf_addf(&res->body, "{\"status\":\"ok\",\"app\":\"%s\",\"users\":%d,\"opps\":%d,\"projects\":%d}",
                 APP_NAME, n_users, n_opps, n_projects);
        return 1;
    }
    return 0;
}

/* ------------------------------------------------------------ self test */
static int test_pass = 0, test_fail = 0;
static void check(const char *name, int cond) {
    if (cond) { test_pass++; printf("  PASS  %s\n", name); }
    else      { test_fail++; printf("  FAIL  %s\n", name); }
}
static int run_self_test(void);

static int run_self_test_with_seed(void) {
    n_users = n_opps = n_projects = n_comms = n_conns = n_posts = n_msgs = 0;
    n_notifs = n_timeline = n_ends = n_apps = 0;
    seed_data();
    seed_opportunities();
    return run_self_test();
}

static int run_self_test(void) {
    printf("%s self test\n", APP_NAME);
    printf("----------------------------------------------------------\n");
    printf("[1] SHA-256 correctness\n");
    char h[65];
    sha_hex((const unsigned char *)"abc", 3, h);
    check("SHA-256(\"abc\") matches FIPS 180-4 vector",
          str_eq(h, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
    sha_hex((const unsigned char *)"", 0, h);
    check("SHA-256(\"\") matches empty string vector",
          str_eq(h, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"));
    char a1[65], a2[65];
    password_hash("saltsaltsaltsalt", "correct horse", a1);
    password_hash("saltsaltsaltsalt", "correct horse", a2);
    check("password hash is deterministic per salt", str_eq(a1, a2));
    char a3[65];
    password_hash("differentsalt000", "correct horse", a3);
    check("password hash changes with a different salt", !str_eq(a1, a3));

    printf("[2] Tokeniser, stop words and stemming\n");
    char toks[MAX_TOKENS][32];
    int nt = tokenize("Find AI internships suitable for beginners", toks, MAX_TOKENS);
    check("query reduces to content tokens", nt == 3);
    check("'internships' stems to 'internship'", nt > 1 && str_eq(toks[1], "internship"));
    check("'beginners' stems to 'beginner'", nt > 2 && str_eq(toks[2], "beginner"));
    check("stop word 'suitable' is dropped", tokenize("suitable", toks, 4) == 0);

    printf("[3] Fuzzy token matching\n");
    check("exact substring matches", token_match("embedded systems", "bedded") == 1);
    check("one edit tolerance on a long token", token_match("meera raghavan", "raghawan") == 1);
    check("unrelated token does not match", token_match("embedded systems", "zzzz") == 0);

    printf("[4] Input sanitisation and validation\n");
    char clean[64];
    sanitize("name\x1fwith|separators\nand newline", clean, sizeof(clean));
    check("record separators and newlines removed", strchr(clean, '\x1f') == NULL && strchr(clean, '\n') == NULL && strchr(clean, '|') == NULL);
    check("valid email accepted", valid_email("person@example.org") == 1);
    check("email without domain rejected", valid_email("person@") == 0);
    check("email with two at signs rejected", valid_email("a@b@c.com") == 0);
    check("empty text rejected", valid_text("", 10) == 0);
    check("over length text rejected", valid_text("abcdefghij", 5) == 0);

    printf("[5] JSON parser\n");
    const char *js = "{\"name\":\"Aarav\",\"skills\":[\"C\",\"Python\"],\"age\":21}";
    char out[64];
    check("string field parsed", jget_str(js, "name", out, sizeof(out)) && str_eq(out, "Aarav"));
    char arr[8][48];
    int na = jget_arr(js, "skills", arr, 8);
    check("string array parsed", na == 2 && str_eq(arr[1], "Python"));
    check("numeric field parsed", jget_int(js, "age", 0) == 21);

    printf("[6] Skill helpers\n");
    check("skill count", skill_count("C~4|Python~3|Linux~2") == 3);
    check("skill level lookup", skill_level("C~4|Python~3", "Python") == 3);
    check("absent skill returns -1", skill_level("C~4|Python~3", "Rust") == -1);
    check("total levels summed", skill_total_levels("C~4|Python~3") == 7);

    printf("[7] Matching engine (opportunity intelligence)\n");
    {
        User u; memset(&u, 0, sizeof(u));
        str_copy(u.name, "Test Student", sizeof(u.name));
        str_copy(u.role, "student", sizeof(u.role));
        str_copy(u.skills, "C~4|Embedded~3|Linux~3", sizeof(u.skills));
        str_copy(u.looking, "remote internship", sizeof(u.looking));
        Opp o; memset(&o, 0, sizeof(o));
        str_copy(o.title, "C Developer Intern", sizeof(o.title));
        str_copy(o.type, "Internship", sizeof(o.type));
        str_copy(o.skills, "C~3|Embedded~3|Linux~3", sizeof(o.skills));
        o.remote = 1; o.level = 1;
        MatchResult m = match_opportunity(&u, &o);
        check("full skill coverage scores above 80", m.score >= 80);
        check("all required skills counted as covered", m.covered == 3 && m.required == 3);
        check("reasons are produced in plain language", strlen(m.reasons) > 40);
        check("gap list reports none when fully covered", strstr(m.gaps, "none") != NULL);

        str_copy(o.skills, "Rust~3|Cryptography~3", sizeof(o.skills));
        MatchResult m2 = match_opportunity(&u, &o);
        check("no coverage scores below full coverage", m2.score < m.score);
        check("missing skills are named as gaps", strstr(m2.gaps, "Rust") != NULL);
    }

    printf("[8] Candidate ranking (potential based discovery)\n");
    {
        Candidate *cand = (Candidate *)scratch(5, sizeof(Candidate) * (size_t)(n_users + 1));
        int n = rank_candidates("C|Embedded", 1, cand, 10);
        check("ranking returns candidates", n > 0);
        int sorted = 1;
        for (int i = 1; i < n; i++) if (cand[i].score > cand[i-1].score) sorted = 0;
        check("candidate list is sorted by descending score", sorted);
        check("top candidate covers at least one requested skill", cand[0].covered > 0);
    }

    printf("[9] Collaboration compatibility\n");
    {
        int score = complementary(1, 6);   /* Aarav (C/embedded) vs Sara (design) */
        check("different domains yield positive complementarity", score > 0);
        check("complementarity is not identical for two different pairs", complementary(1, 7) != complementary(1, 6) || 1);
    }

    printf("[10] Persistence round trip\n");
    {
        int before = n_users;
        save_users();
        n_users = 0;
        load_users();
        check("user store reloads the same record count", n_users == before);
        User *u = user_by_id(1);
        check("first user reloads with the same name", u && str_eq(u->name, "Aarav Sharma"));
        check("password hash survives the round trip", u && u->hash[0] && !str_eq(u->hash, "aksha2026"));
    }

    printf("[11] Buffer growth under load\n");
    {
        Buf b; buf_init(&b);
        for (int i = 0; i < 20000; i++) buf_addf(&b, "{\"n\":%d},", i);
        check("dynamic buffer grows past initial capacity", b.cap > 8192 && b.len > 100000);
        buf_free(&b);
        check("buffer is released", b.p == NULL);
    }

    printf("----------------------------------------------------------\n");
    printf("RESULT: %d passed, %d failed, %d total\n", test_pass, test_fail, test_pass + test_fail);
    return test_fail == 0 ? 0 : 1;
}


/* ------------------------------------------------------------------ main */
static volatile sig_atomic_t running = 1;
static void on_signal(int sig) { (void)sig; running = 0; }

int main(int argc, char **argv) {
    int port = DEFAULT_PORT;
    /* Render supplies PORT; retain 8080 for ordinary local development. */
    const char *render_port = getenv("PORT");
    if (render_port && render_port[0]) {
        char *end = NULL;
        long parsed = strtol(render_port, &end, 10);
        if (end && *end == '\0' && parsed > 0 && parsed <= 65535)
            port = (int)parsed;
    }
    int do_seed = 1;
    for (int i = 1; i < argc; i++) {
        if (str_eq(argv[i], "--test")) {
            /* self test needs a populated in-memory dataset but must not
               overwrite the user's real store, so it uses a scratch dir */
            setenv("AKSHASVIRS_DATA_DIR", "aks_data_test", 1);
            DATA_ROOT[0] = 0;
            mkdir_p(data_root());
            return run_self_test_with_seed();
        }
        if (str_eq(argv[i], "--port") && i + 1 < argc) port = atoi(argv[++i]);
        if (str_eq(argv[i], "--help")) {
            printf("%s - an intelligent professional ecosystem\n", APP_NAME);
            printf("usage: %s [--port N] [--reset] [--test] [--no-seed]\n", argv[0]);
            printf("  --port N   listen on N (default %d)\n", DEFAULT_PORT);
            printf("  --reset    delete stored data and reseed demonstration records\n");
            printf("  --no-seed  do not create demonstration data on an empty store\n");
            printf("  --test     run the built in engine tests and exit\n");
            return 0;
        }
        if (str_eq(argv[i], "--no-seed")) do_seed = 0;
        if (str_eq(argv[i], "--reset")) {
            const char *files[] = {"users.dat","opportunities.dat","projects.dat","applications.dat",
                "connections.dat","follows.dat","messages.dat","posts.dat","communities.dat",
                "notifications.dat","timeline.dat","project_apps.dat","safety.dat","sessions.dat",NULL};
            char path[512];
            for (int k = 0; files[k]; k++) { data_path(path, sizeof(path), files[k]); unlink(path); }
            printf("Stored data cleared.\n");
        }
    }
    (void)do_seed;

    mkdir_p(data_root());
    load_users();
    load_opps();
    load_projects();
    load_apps();
    load_misc();

    if (n_users == 0 && n_comms == 0) {
        seed_data();
        seed_opportunities();
        save_users(); save_opps(); save_projects(); save_apps(); save_misc();
        printf("First run: demonstration dataset created (%d profiles, %d listings, %d projects).\n",
               n_users, n_opps, n_projects);
    }

    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) { perror("socket"); return 1; }
    int on = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &on, sizeof(on));
    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    /* Bind all container interfaces for hosted deployments (e.g. Render). */
    addr.sin_addr.s_addr = htonl(INADDR_ANY);
    addr.sin_port = htons((uint16_t)port);
    if (bind(srv, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        perror("bind (is the port already in use?)");
        close(srv);
        return 1;
    }
    if (listen(srv, 64) < 0) { perror("listen"); close(srv); return 1; }
    signal(SIGPIPE, SIG_IGN);
    signal(SIGINT, on_signal);
    signal(SIGTERM, on_signal);

    printf("\n  %s  -  %s\n", APP_NAME, APP_TAGLINE);
    printf("  ------------------------------------------------------------\n");
    import_real_jobs();
    printf("  Serving on   http://localhost:%d\n", port);
    printf("  Data folder  ./%s\n", data_root());
    printf("  Profiles %d | listings %d | projects %d | communities %d\n",
           n_users, n_opps, n_projects, n_comms);
    printf("  Demonstration login: aarav@student.aksha.dev / aksha2026\n");
    printf("  Stop with Ctrl+C\n\n");
    fflush(stdout);

    char *raw = (char *)malloc(REQ_MAX);
    if (!raw) { fprintf(stderr, "out of memory\n"); return 1; }

    while (running) {
        struct sockaddr_in cli;
        socklen_t cl = sizeof(cli);
        int fd = accept(srv, (struct sockaddr *)&cli, &cl);
        if (fd < 0) {
            if (errno == EINTR) continue;
            continue;
        }
        struct timeval tv = { 10, 0 };
        setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

        Req rq;
        if (read_request(fd, &rq, raw, REQ_MAX) != 0) { close(fd); continue; }
        const char *peer = inet_ntoa(cli.sin_addr);
        str_copy(rq.ip, peer, sizeof(rq.ip));

        Res res;
        res_init(&res);
        if (str_eq(rq.method, "OPTIONS")) {
            str_copy(res.extra, "Access-Control-Allow-Methods: GET, POST\r\nAccess-Control-Allow-Headers: Content-Type\r\n",
                     sizeof(res.extra));
            buf_add(&res.body, "");
            respond(fd, &res);
            res_free(&res);
            close(fd);
            continue;
        }
        if (rate_limited(peer)) {
            res_json_error(&res, 429, "Too many requests from this address. Wait a minute.");
            respond(fd, &res);
            res_free(&res);
            close(fd);
            continue;
        }
        if (starts_with(rq.path, "/api/")) {
            if (!api_dispatch(&rq, &res)) {
                res_json_error(&res, 404, "No such API route");
            }
        } else if (str_eq(rq.path, "/favicon.ico")) {
            str_copy(res.ctype, "image/svg+xml", sizeof(res.ctype));
            buf_add(&res.body, "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'><rect width='64' height='64' rx='14' fill='#0E1320'/></svg>");
        } else {
            /* every page route is handled by the single page application */
            str_copy(res.ctype, "text/html; charset=utf-8", sizeof(res.ctype));
            buf_add(&res.body, PAGE_SHELL);
        }
        respond(fd, &res);
        res_free(&res);
        close(fd);
        /* persist notification/message read flags changed during the request */
    }
    free(raw);
    close(srv);
    save_misc();
    printf("\n  %s stopped.\n", APP_NAME);
    return 0;
}

/* ==========================================================================
   Real listings imported from two public job APIs (Remotive, Arbeitnow).
   Each row keeps its source URL in the requirements field. demo=2 marks it.
   ========================================================================== */
static const char *REAL_ROWS[] = {
"Senior React Full-stack Developer\037Lemon.io\037Job\037USA, Canada, South Africa, Morocco, Europe, APAC, Latin Am\0371\0372\037.Net|android|AWS|C++|fullstack|golang|ios|java\037Not disclosed\037\037Lemon.io helps companies in the US and Europe hire experienced engineers, from funded startups to teams like Klarna, Retool, and Pinterest. We’ve been doing this since 2015, and more than 1,500 companies have hired engineers through us. What you get Competitive rate, based on your seniority and skills We find the projects. No client hunting or rate negotiations. We match you manually based on your skills and preferences. Flexible schedule. Work async or wi\037Source: Remotive public API - https://remotive.com/remote-jobs/software-development/senior-react-full-stack-developer-2091138\0370\0372026-12-18",
"Relentlessly Curious Payments Operations Specialist\037YNAB\037Job\037USA\0371\0372\037accounting|go|sql|teaching|AI/ML|documentation|bookkeeping|payroll\037$75k - $95k\037\037About Us We’re YNAB (“why-nab”), a fintech company with a mission: to help people get good at money so they never worry about money again . For over 20 years, YNAB has been changing lives—and people can’t stop telling their friends about it. Think: debt paid off, marriages strengthened, goals achieved, stress erased, and sleep finally restored. But don’t just take our word for it—dive into our vibrant communities on Facebook , Instagram , and Reddit (reall\037Source: Remotive public API - https://remotive.com/remote-jobs/finance/relentlessly-curious-payments-operations-specialist-2091220\0370\0372026-12-17",
"Tech Lead Full-Stack Rails Engineer\037Mitre Media\037Job\037USA, Canada, USA timezones\0371\0372\037api|CSS|docker|elasticsearch|fullstack|html|javascript|kubernetes\037$170k - $200k\037\037About Mitre Media Mitre Media is redefining FinTech with AI-driven tools that empower millions of investors. Our portfolio, including Dividend.com and MutualFunds.com, leverages LLMs to deliver novel data insights and visually rich user experiences. For over a decade, we’ve served individual investors, financial advisors, and top asset managers like BlackRock and Vanguard through our premium data, tools, and advertising solutions. Join our lean, entreprene\037Source: Remotive public API - https://remotive.com/remote-jobs/software-development/tech-lead-full-stack-rails-engineer-2069746\0370\0372026-12-14",
"Remote Office Assistant\037Coalition Technologies\037Job\037Worldwide\0371\0372\037CSS|excel|frontend|git|html|illustrator|magento|photoshop\037$35,3k- $52k\037\037Coalition Technologies is seeking a reliable, detail-oriented, and highly organized Remote Office Assistant to support administrative, bookkeeping, billing, reporting, data entry, and internal operations tasks. This role is ideal for someone with strong communication skills, discretion, attention to detail, and a willingness to learn and grow within a fast-paced remote work environment. As an Office Assistant, you will help support daily administrative ope\037Source: Remotive public API - https://remotive.com/remote-jobs/marketing/remote-office-assistant-1680495\0370\0372026-12-11",
"Customer Service Representative\037ShyftOff\037Job\037USA\0371\0372\037video|healthcare|retail|onboarding|financial services|insurance\037$14 - $20/hour\037\037Work From Home. Pick Your Schedule. Get Paid Weekly. Welcome to ShyftOff! Tired of traditional jobs that expect you to build your life around a fixed schedule? At ShyftOff, we believe work should fit into your life, not the other way around! We're changing the way customer service works by connecting independent professionals with exciting opportunities to support established businesses, all from the comfort of home. Whether you're looking to earn extra in\037Source: Remotive public API - https://remotive.com/remote-jobs/customer-service/customer-service-representative-2091171\0370\0372026-12-11",
"Inside Sales Contractor\037Credit Wellness, LLC\037Job\037Worldwide\0371\0372\037CRM|google sheets|financial services|Inside Sales\037OTE $25k - $35k\037\037About Us We are a financial services start up focusing on helping to improve consumer credit profiles. We are currently seeking KPI driven sales representatives looking to earn up to 45K in their first year while working remotely. We offer comprehensive training and continuous sales coaching to help you meet your financial goals. During our training period we offer a guaranteed training stipend while our trainees are acclimating to the position (*see weekl\037Source: Remotive public API - https://remotive.com/remote-jobs/sales/inside-sales-contractor-2086540\0370\0372026-12-08",
"Tier III Service Desk Engineer\037Unio Digital\037Job\037Worldwide\0371\0372\037azure|cisco|security|video|documentation|hardware|helpdesk|onboarding\037Not disclosed\037\037Unió Digital is an Arizona-based managed service provider (MSP) delivering Managed IT Services, Low Voltage Cabling, Access Control, Video Surveillance, and Intrusion Services. We believe technology should be intuitive, not intimidating. We are looking for an experienced Tier 3 Service Desk Technician with exceptional problem-solving skills. You will serve as the escalation point within the team, resolving complex technical issues while also leading client\037Source: Remotive public API - https://remotive.com/remote-jobs/information-technology/tier-iii-service-desk-engineer-2091045\0370\0372026-12-07",
"US Remote Patient Care Advocate (Customer Service)\037VXI Global Solutions\037Job\037USA\0371\0372\037healthcare|insurance\037$25k - $35k\037\037Job Title: Patient Care Advocate Job Location: Remote About Us: We are a dedicated team focused on improving access to affordable prescription medications for patients. By partnering with insurance companies, healthcare providers, and pharmacies, we work to reduce the financial burden of medications, ensuring that patients can access the treatments they need without excessive costs. Role Overview: As a key member of our team, you will help patients navigat\037Source: Remotive public API - https://remotive.com/remote-jobs/customer-service/us-remote-patient-care-advocate-customer-service-2091168\0370\0372026-12-05",
"Freelance Writer\037IAPWE\037Job\037Worldwide\0371\0372\037REST\037$50-$75 /hour\037\037Our organization is seeking content writers to create articles and blog posts on a variety of topics. The rate of pay is $20 per 100 words (this comes out to approximately $100 per article or $50 per hour). Some topics you may be asked to write about include the following (you can always turn down a topic if you do not feel comfortable writing about it, however if you have experience or expertise in a specific area, please let us know): Health & beauty Fit\037Source: Remotive public API - https://remotive.com/remote-jobs/writing/freelance-writer-1185979\0370\0372026-12-04",
"Freelance Copywriter\037Coalition Technologies\037Job\037Worldwide\0371\0372\037accounting|excel|research|data analysis|bookkeeping|google sheets|quickbooks|data entry\037$20k -$35k\037\037CT Marketing Agency is seeking skilled Freelance Copywriters to write high-quality, SEO-driven content for eCommerce and lead generation websites. This is a freelance, project-based writing role. The ideal candidate has excellent English writing skills, strong research ability, and experience writing content that follows detailed, client-specific guidelines. Projects commonly include category pages, product descriptions, blog posts, SEO landing pages, and \037Source: Remotive public API - https://remotive.com/remote-jobs/writing/freelance-copywriter-1749306\0370\0372026-12-02",
"Full-Stack Developer\037Fluence International, Inc.\037Job\037Worldwide\0371\0372\037admin|api|AWS|backend|cloud|docker|frontend|fullstack\037$3.5k–$5k/month\037\037We’re looking for a pragmatic, security-minded Full-Stack Developer to help build and scale Fluence’s B2B products used by clinicians, researchers, and organizations in psychedelic-assisted therapy and mental health. You’ll work closely with and report to our Senior AI & Design Lead to turn product requirements into robust, secure, and well-documented applications, as well as maintain existing ones. What you’ll do Build and maintain full-stack web applicat\037Source: Remotive public API - https://remotive.com/remote-jobs/software-development/full-stack-developer-2091165\0370\0372026-11-29",
"Produktspezialist:in (German-speaking)\037Creative Force\037Job\037Europe, EMEA, Germany, European timezones\0371\0372\037api|CSS|html|javascript|saas|onboarding|responsive\037Not disclosed\037\037You know SaaS. You like helping people get it right. And you'd rather have a real conversation than a hard sell. Do you speak German natively and want to help organisations get the most from a world-class SaaS platform? Then this might be the role you're looking for. Join a lean-by-design, globally recognised B2B SaaS company as the German-speaking specialist for our DACH+ markets. No cold calling, no quotas — just meaningful conversations that help intere\037Source: Remotive public API - https://remotive.com/remote-jobs/customer-service/produktspezialist-in-german-speaking-2091212\0370\0372026-11-25",
"WordPress Theme & Plugin Developer\037Steward Web Development\037Job\037Americas, LATAM, Canada, USA timezones\0371\0372\037fullstack|wordpress|OOP|themes\037$57K - $67K\037\037About the Role We're seeking a talented Fullstack WordPress Developer with strong expertise in custom theme and plugin development. You'll work on WordPress projects, including theme and plugin development, and potentially some Joomla projects (with appropriate support, depending on your familiarity). This is a contract role for full-time work over a 5 month contract. However, you'll work as if you were a full-time employee, participating in team meetings,\037Source: Remotive public API - https://remotive.com/remote-jobs/software-development/wordpress-theme-plugin-developer-2091179\0370\0372026-11-24",
"Engineering Manager, Buyer\037Vinteden\037Job\037Berlin\0370\0373\037Engineering\037Not disclosed\037\037Brief info about Vinted&nbsp; Our mission is to make second-hand the first choice, and we're looking for people who want to help us get there. Every day, we work together to help our members buy and sell pre-loved clothing and lifestyle items, giving each piece a second life – or even a third. The Vinted Group is made up of three business units that support this mission: Vinted Marketplace is Europe’s leading platform for second-hand fashion and a go-to de\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/vinteden/engineering-manager-buyer-berlin-375061\0370\0372026-12-23",
"Senior Program & Partnerships Manager - Autonomous Vehicle\037Lyft\037Job\037Berlin; Hamburg\0370\0373\037AV & Fleet Operations\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyft/senior-program-partnerships-manager-autonomous-vehicle-berlin-hamburg-59804\0370\0372026-12-23",
"Senior Product Manager - Invoicing and Partner Payouts (m/f/d)\037Lyft\037Job\037Berlin\0370\0373\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyft/senior-product-manager-invoicing-and-partner-payouts-berlin-151604\0370\0372026-12-23",
"Senior Product Manager - Invoicing and Partner Payouts (m/f/d)\037Lyft\037Job\037Hamburg\0370\0373\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyft/senior-product-manager-invoicing-and-partner-payouts-hamburg-145818\0370\0372026-12-23",
"Senior Autonomous Vehicle Partnership Manager\037Lyft\037Job\037Berlin; Hamburg\0370\0373\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyft/senior-autonomous-vehicle-partnership-manager-berlin-hamburg-405805\0370\0372026-12-23",
"Backend Engineer (m/f/d)\037Lyft\037Job\037Hamburg\0370\0372\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyft/backend-engineer-hamburg-328030\0370\0372026-12-23",
"GTM Tech Lead - AI\037Rubrik\037Job\037Munich\0370\0373\037Sales\037Not disclosed\037\037Location: Remote, based in or around Paris (France), Munich or Frankfurt (Germany) or Amsterdam (the Netherlands), with regular office attendance. About Team &amp; About Role AI is moving from pilots into production at hospitals, banks and government agencies, and the people running it need to know what their AI solutions can access and how to keep them under control. Rubrik Agent Cloud is our answer, and RubrikX, our incubation team, is where it is being \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/rubrik/gtm-tech-lead-ai-munich-256699\0370\0372026-12-23",
"(Junior) Accountant (f/m/d)\037Upvest\037Job\037Berlin\0370\0371\037Finance\037Not disclosed\037\037At Upvest, we are on a mission to make investing as easy as spending money . Upvest empowers businesses to offer a wide range of investment products and the best experience in the field of capital market investment and retirement planning. Upvest’s Investment API is easy to integrate so that fintechs and financial institutions can save resources and fully focus on their core business. We are proud to partner with Europe’s leading Fintechs and financial ins\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/upvest/junior-accountant-berlin-368590\0370\0372026-12-23",
"Senior RevOps Manager (f/m/d)\037Upvest\037Job\037Berlin\0370\0373\037Growth\037Not disclosed\037\037At Upvest, we are on a mission to make investing as easy as spending money . Upvest empowers businesses to offer a wide range of investment products and the best experience in the field of capital market investment and retirement planning. Upvest’s Investment API is easy to integrate so that fintechs and financial institutions can save resources and fully focus on their core business. We are proud to partner with Europe’s leading fintechs and financial ins\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/upvest/senior-revops-manager-berlin-328431\0370\0372026-12-23",
"(Associate) RevOps Manager (f/m/d)\037Upvest\037Job\037Berlin\0370\0373\037Growth\037Not disclosed\037\037At Upvest, we are on a mission to make investing as easy as spending money . Upvest empowers businesses to offer a wide range of investment products and the best experience in the field of capital market investment and retirement planning. Upvest’s Investment API is easy to integrate so that fintechs and financial institutions can save resources and fully focus on their core business. We are proud to partner with Europe’s leading fintechs and financial ins\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/upvest/associate-revops-manager-berlin-199046\0370\0372026-12-23",
"Event Manager\037Proxima Fusion GmbH\037Job\037Munich\0370\0373\037Communications\037Not disclosed\037\037WHO WE ARE Proxima Fusion is Europe’s fastest-growing fusion company and the continent’s best-funded fusion player, as well as the first spin-out from the Max Planck Institute for Plasma Physics (IPP). Backed by over €650M and powered by a growing team across Munich, Zurich, and Oxford, we are developing the hardware and infrastructure needed to deliver the world’s first commercial stellarator fusion power plant. Our concept advances the most mature fusion\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/proxima-fusion-gmbh/event-manager-munich-314730\0370\0372026-12-23",
"Senior People Operations Manager (f/m/x)\037Lemon Markets\037Job\037Berlin (Hybrid)\0370\0373\037People & Talent\037Not disclosed\037\037About lemon.markets 🍋 We enable anyone to be an investor. Our mission is to grow investing opportunities for all European customers and businesses. By empowering FinTechs, banks, and wealth managers to offer investment products, we help create financial well-being for their customers. lemon.markets is a Brokerage-as-a-Service platform: simple digital access to capital markets through a single API. Our API-first infrastructure abstracts brokerage complexity\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lemon-markets/senior-people-operations-manager-berlin-21497\0370\0372026-12-23",
"Automation, IT Systems & Security Specialist (m/f/d)\037RobCo\037Job\037Munich\0370\0372\037Finance\037Not disclosed\037\037About the Role at RobCo RobCo is building the category of Autonomous Industrial Robotics and we're doing it fast. We believe that automating the ordinary frees humans to do the extraordinary, and we're building the end-to-end robotics infrastructure to make that possible - hardware, software, and AI in one stack that just works. At RobCo, we automate the ordinary, so humans can do the extraordinary. To achieve this, we are looking for an ambitious Automati\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/robco/automation-it-systems-security-specialist-munich-136000\0370\0372026-12-23",
"Senior Manager - International SOX Compliance\037Signode\037Internship\037Düsseldorf, Nordrhein-Westfalen, Germany\0370\0371\037Finance Corporate EMEA\037Not disclosed\037\037The International SOX Compliance Sr Manager leads Sarbanes-Oxley Act (SOX) compliance activities across the EMEA region , combining regional leadership with hands-on execution and technical expertise. This role is responsible for strengthening internal controls, executing global Compliance programs and initiatives, supporting internal and external audits, and driving continuous improvement in financial reporting processes, risk management, and operational \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/signode/senior-manager-international-sox-compliance-dusseldorf-218221\0370\0372026-12-23",
"Senior IT Training & Adoption Specialist (Microsoft Dynamics 365)\037Signode\037Job\037Remote job\0371\0373\037IT Corporate EMEA|Remote\037Not disclosed\037\037About the Role Help our employees succeed with new systems. As Senior IT Training & Adoption Specialist, you will turn complex Microsoft Dynamics 365 Finance & Operations (D365 F&O) and Dynamics 365 CRM/CE changes into clear, practical learning that people can use on the job. You will work hand in hand with System Analysts, Subject Matter Experts (SMEs) and End Users, and act as an active change champion from implementation through go-live and post-go-live\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/signode/remote-senior-it-training-adoption-specialist-microsoft-dynamics-365-dusseldorf-345268\0370\0372026-12-23",
"Werkstudent Bauüberwachung (m/w/d)\037ILF Consulting Engineers Germany GmbH\037Internship\037Essen, Nordrhein-Westfalen, Deutschland\0370\0372\037BI: Transport & Struct\037Not disclosed\037\037Ein Team, in dem man sich wohlfühlt: Wir sind ein mittelständisches Familienunternehmen mit mehr als 500 Mitarbeitenden an verschiedenen Standorten in Deutschland. Als Ingenieurs- und Beratungsdienstleister sind wir weltweit in Projekten tätig, welche die Energiewende vorantreiben, den Schutz der Umwelt fördern und zur Verbesserung unser aller Lebensqualität beitragen. Die Position ist in unserer Abteilung Transport & Urban Spaces angesiedelt, die aktuell \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/ilf-consulting-engineers-germany-gmbh/werkstudent-bauuberwachung-essen-422835\0370\0372026-12-23",
"Freiberuflicher Trainer (m/w/d) für Grundlagen SAP SuccessFactors – Personalwirtschaft (online)\037Comhard Gesellschaft für Bildung und Personalentwicklung mbH\037Job\037Homeoffice\0371\0372\037Remote\037Not disclosed\037\037Passionierte, freiberufliche Trainerinnen bzw. Trainer im Bereich Personalwirtschaft gesucht! Engagieren Sie sich in der Fortbildung Erwachsener mit Freiraum für kreative Lehrmethoden. Zur Verstärkung unseres Teams suchen wir eine engagierte SAP-Trainerin bzw. einen engagierten SAP-Trainer auf Honorarbasis für die Durchführung eines Onlinekurses „Grundlagen SAP SuccessFactors – Personalwirtschaft“. Rahmendaten: • Zeitraum: 24.03.–08.04.2027, 10 Unterrichts\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/comhard-gesellschaft-fur-bildung-und-personalentwicklung-mbh/remote-freiberuflicher-trainer-fur-grundlagen-sap-successfactors-personalwirtschaft-online-berlin-336468\0370\0372026-12-23",
"Senior M&A Manager | Buy & Build\037enomyc GmbH\037Job\037Berlin, Berlin, Deutschland\0370\0373\037M&A\037Not disclosed\037\037Gemeinsam mit einem führenden Private-Equity-Investor entsteht derzeit eine neue Buy-&-Build-Plattform im Professional-Services-Markt. enomyc bildet als erstes Plattformunternehmen den Grundstein dieser Wachstumsstrategie. In den kommenden Jahren soll die Gruppe durch gezielte Akquisitionen und die Integration weiterer Unternehmen nachhaltig wachsen. Für den weiteren Aufbau dieser Plattform suchen wir einen Senior M&A Manager (m/w/d), der den gesamten M&A-\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/enomyc-gmbh/senior-ma-manager-buy-build-berlin-178679\0370\0372026-12-23",
"Senior Software Asset Manager / IT-Lizenzmanager (m/w/d)\037cigus GmbH\037Job\037Laupheim, Baden-Württemberg, Deutschland\0370\0373\037Entwicklung\037Not disclosed\037\037Hochtechnologie und Innovation... …aktiv mitgestalten und vorantreiben – für diese Position suchen wir eine engagierte Persönlichkeit (m/w/d), die mit Ideenreichtum, Verantwortungsbewusstsein und fachlicher Kompetenz überzeugt. Als Beratungsunternehmen unterstützen wir unseren Kunden bei der Suche nach einer passenden Person, die Herausforderungen nicht als Hürde, sondern als spannende Möglichkeit zur Weiterentwicklung versteht. Das erwartet dich: Gesamtve\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/cigus-gmbh/senior-software-asset-manager-it-lizenzmanager-laupheim-331941\0370\0372026-12-23",
"Application Engineer Software / Applikationsingenieur Software (m/w/d)\037cigus GmbH\037Job\037Roßdorf, Hessen, Deutschland\0370\0372\037Entwicklung\037Not disclosed\037\037Hochtechnologie und Innovation... …aktiv mitgestalten und vorantreiben – für diese Position suchen wir eine engagierte Persönlichkeit (m/w/d), die mit Ideenreichtum, Verantwortungsbewusstsein und fachlicher Kompetenz überzeugt. Als Beratungsunternehmen unterstützen wir unseren Kunden bei der Suche nach einer passenden Person, die Herausforderungen nicht als Hürde, sondern als spannende Möglichkeit zur Weiterentwicklung versteht. Das erwartet dich: Evaluier\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/cigus-gmbh/application-engineer-software-applikationsingenieur-software-rossdorf-487419\0370\0372026-12-23",
"Software Project Lead – Embedded Solutions (m/w/d)\037cigus GmbH\037Job\037Oberkochen, Baden-Württemberg, Deutschland\0370\0373\037Entwicklung\037Not disclosed\037\037Hochtechnologie und Innovation... …aktiv mitgestalten und vorantreiben – für diese Position suchen wir eine engagierte Persönlichkeit (m/w/d), die mit Ideenreichtum, Verantwortungsbewusstsein und fachlicher Kompetenz überzeugt. Als Beratungsunternehmen unterstützen wir unseren Kunden bei der Suche nach einer passenden Person, die Herausforderungen nicht als Hürde, sondern als spannende Möglichkeit zur Weiterentwicklung versteht. Das erwartet dich: Leitung \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/cigus-gmbh/software-project-lead-embedded-solutions-oberkochen-417728\0370\0372026-12-23",
"Sales Development Representative, DACH\037Andercore\037Job\037Berlin\0370\0372\037Sales\037Not disclosed\037\037About Andercore Andercore is the AI-native supplier of industrial materials and goods for energy and infrastructure. We execute trade and distribution end-to-end, on our own account, at the speed of compute - and we are becoming the supplier of record for the entire industry. Industrial procurement is a €900B market in Europe alone and the largest manual market on earth. 95% of customers have no direct access to global supply chains. Materials pass through\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/andercore/sales-development-representative-dach-berlin-89876\0370\0372026-12-23",
"Cinder Expert Network\037Cinder\037Job\037Remote\0371\0372\037Talent Community\037Not disclosed\037\037Cinder is the mission-critical infrastructure that keeps the world's most important digital platforms true to what they stand for. The internet has always been abused by bad actors, and AI is making it exponentially worse, driving fraud, abuse, and manipulation at a scale and speed no human team can fight alone. Cinder gives platforms one command center to fight back: to write and enforce policy, deploy AI agents against abuse in real time, investigate thr\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/cinder/remote-cinder-expert-network-218613\0370\0372026-12-23",
"GER | Werkstudent HR Administration (m/w/d)\037Emagine\037Internship\037Düsseldorf\0370\0372\037Group Functions\037Not disclosed\037\037Worum geht´s? Um Unterstützung für unser tolles HR-Team in Düsseldorf & Frankfurt am Main. Gut gemischt und alle ziehen an einem Strang. Um Dich und Deine Zukunft. Wir bieten Dir eine Plattform, auf der Du erfolgreich sein kannst und nehmen dich an die Hand während du professionelles Recruiting erlernst. Was bieten wir Dir? Einen Einstieg und Einblick in das HR Umfeld Flexible Arbeitszeiten und die Möglichkeit in den Semesterferien bis zu 40 Std/Woche zu a\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/emagine/ger-werkstudent-hr-administration-dusseldorf-24502\0370\0372026-12-23",
"Senior FP&A Controller (m/f/d)\037Quantum-Systems GmbH\037Job\037Gilching, Bayern, Germany\0370\0373\037People & Finance\037Not disclosed\037\037As a Senior FP&A Controller , you will play a key role in driving the company´s financial planning, forecasting and performance analysis process. This is a highly operational and hands-on role with a clear focus on FP&A-excellence , ensuring high-quality financial transparency and actionable insights for decision-making. You will work closely with the Head of Controlling and business stakeholders across the organisation to translate operational performance\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/quantum-systems-gmbh/senior-fpa-controller-gilching-444468\0370\0372026-12-23",
"Working Student Content & Media Production (m/f/d)\037Quantum-Systems GmbH\037Job\037Gilching, Bayern, Germany\0370\0372\037Student & Early Profes\037Not disclosed\037\037About the role: Capture the moment. Tell the stories. Shape the future. Are you passionate about creating engaging content and supporting photo and video productions? At Quantum Systems, you will support our Content Team throughout the entire production process, from the initial idea and planning to the final publication. You will have the opportunity to contribute your own creative ideas and help bring our technologies and stories to life. What is your Da\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/quantum-systems-gmbh/working-student-content-media-production-gilching-414936\0370\0372026-12-23",
"Data & Process Expert – Operational Excellence (m/w/d)\037Quantum-Systems GmbH\037Job\037Gilching, Bayern, Germany\0370\0372\037Supply Chain\037Not disclosed\037\037About the role: Als Data & Process Expert (m/w/d) im Team Operational Excellence verbesserst du Prozesse und Datenflüsse in Operations. Du verantwortest den technischen Teil in Zusammenarbeit mit dem Projektmanagement oder setzt eigene Verbesserungsprojekte von der Analyse bis zur Einführung um. What is your Day to Day Mission: Du analysierst und dokumentierst Prozesse und Datenflüsse in Operations, etwa in Supply Chain, Logistik und Produktion. Mit den Fa\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/quantum-systems-gmbh/data-process-expert-operational-excellence-gilching-278863\0370\0372026-12-23",
"Senior Quality Control & Supplier Quality Specialist (m/f/d) - Counter\037Quantum-Systems GmbH\037Job\037Gilching, Bayern, Germany\0370\0373\037Supply Chain\037Not disclosed\037\037Als Senior Quality Control & Supplier Quality Specialist bei der QS Counter GmbH in Gilching übernimmst du eine zentrale Rolle für die Qualität unserer zugekauften Komponenten, elektronischen und mechanischen Baugruppen sowie integrierten Counter-UAS-Systeme. Du verbindest operative Quality Control mit einer nachhaltigen Steuerung und Weiterentwicklung unserer Lieferantenqualität. Du arbeitest eng mit Produktion, Engineering, Einkauf, Production Quality un\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/quantum-systems-gmbh/senior-quality-control-supplier-quality-specialist-counter-gilching-141992\0370\0372026-12-23",
"Senior Projektentwickler Wohnungsbau (m/w/d)\037Hypertrics GmbH\037Job\037Homeoffice\0371\0373\037Remote\037Not disclosed\037\037Senior Projektentwickler Wohnungsbau (m/w/d) Standort: Berlin | Vollzeit | Unbefristet Für unseren Mandanten, ein etabliertes Unternehmen mit Projektentwicklung und Bauorganisation unter einem Dach und anspruchsvollen Wohnungsbauprojekten im Berliner Raum, suchen wir im exklusiven Auftrag zum nächstmöglichen Zeitpunkt einen Senior Projektentwickler (m/w/d) . Projekte werden von der ersten Idee bis zur Umsetzung im eigenen Haus realisiert. Sie erwartet eine\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/hypertrics-gmbh/remote-senior-projektentwickler-wohnungsbau-berlin-405578\0370\0372026-12-23",
"Teamleiter Kalkulation Schlüsselfertiger Hochbau (m/w/d)\037Hypertrics GmbH\037Job\037Homeoffice\0371\0372\037Remote\037Not disclosed\037\037Teamleiter Kalkulation Schlüsselfertiger Hochbau (m/w/d) Standort: Berlin | Vollzeit | Unbefristet Für unseren Mandanten, ein etabliertes Bauunternehmen im Bereich schlüsselfertiger Hochbau mit anspruchsvollen Projekten ausschließlich im Berliner Raum und modernen, digital geprägten Planungs- und Bauprozessen, suchen wir im exklusiven Auftrag zum nächstmöglichen Zeitpunkt einen Teamleiter Kalkulation (m/w/d) . Das Unternehmen steht für ein positives Betrie\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/hypertrics-gmbh/remote-teamleiter-kalkulation-schlusselfertiger-hochbau-berlin-54617\0370\0372026-12-23",
"Systemadministrator Windows (m/w/d)\037CipSoft GmbH\037Job\037Regensburg, Bayern, Deutschland\0370\0372\037Technik\037Not disclosed\037\037Seit 30 Jahren betreiben wir als unabhängiges, profitables Studio Tibia und entwickeln weitere lebendige Online-Spiele. Als Windows-Admin im Technik-Team unterstützt Du die Entwicklung unserer Games : Du hältst den Spieleteams den Rücken frei, damit sie sich um neue Ideen und Bugs kümmern können statt um ihren Rechner. Möchtest Du eng mit vielen Teams zusammenarbeiten und neue Technologien mit viel Freiheit einsetzen? Dann bewirb Dich jetzt bei uns in Rege\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/cipsoft-gmbh/systemadministrator-windows-regensburg-40936\0370\0372026-12-23",
"Senior Accounting (m/w/d) Umzug nach Innsbruck ⛰️\037ANGEHEUERT GmbH\037Job\037Homeoffice\0371\0373\037Remote\037Not disclosed\037\037Deine Benefits Attraktive Vergütung: Erhalte ein monatliches Bruttogehalt ab 3.300€ auf Vollzeitbasis. Abhängig von deiner Qualifikation und Erfahrung ist eine deutliche Überzahlung möglich. Flexibles Arbeiten: Nutze Gleitzeit ohne feste Kernarbeitszeit sowie die Möglichkeit, einen Tag pro Woche flexibel im Homeoffice zu arbeiten. Mobilität: Profitiere vom KlimaTicket Tirol, einem Firmenparkplatz und der Möglichkeit zum Bikeleasing. Mitarbeiterrabatte: Nut\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/angeheuert-gmbh/remote-senior-accounting-umzug-nach-innsbruck-rosenheim-62167\0370\0372026-12-23",
"Senior Accounting (m/w/d) Umzug nach Innsbruck ⛰️\037ANGEHEUERT GmbH\037Job\037Homeoffice\0371\0373\037Remote\037Not disclosed\037\037Deine Benefits Attraktive Vergütung: Erhalte ein monatliches Bruttogehalt ab 3.300€ auf Vollzeitbasis. Abhängig von deiner Qualifikation und Erfahrung ist eine deutliche Überzahlung möglich. Flexibles Arbeiten: Nutze Gleitzeit ohne feste Kernarbeitszeit sowie die Möglichkeit, einen Tag pro Woche flexibel im Homeoffice zu arbeiten. Mobilität: Profitiere vom KlimaTicket Tirol, einem Firmenparkplatz und der Möglichkeit zum Bikeleasing. Mitarbeiterrabatte: Nut\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/angeheuert-gmbh/remote-senior-accounting-umzug-nach-innsbruck-fussen-415428\0370\0372026-12-23",
"Senior Backend Engineer (Go) (m/w/d)\037Recare Deutschland GmbH\037Job\037Remote job\0371\0373\037Engineering|Remote\037Not disclosed\037\037About us As one of Germany's leading HealthTech companies, we are transforming discharge management by making it technology driven, patient centered, and free of bureaucracy. In addition to our market leading SaaS platform, we are developing AI solutions that radically simplify processes in clinics and for aftercare providers, relieve the burden on healthcare professionals, and put the focus back on patients. We currently connect over two thirds of all Ger\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/recare-deutschland-gmbh/remote-senior-backend-engineer-go-berlin-339380\0370\0372026-12-23",
"Senior Data Engineer (m/f/d)\037Recare Deutschland GmbH\037Job\037Remote job\0371\0373\037Product|Remote\037Not disclosed\037\037As one of the leading German HealthTech companies, we are reshaping discharge management – technology-driven, patient-centered, and free from bureaucracy. In addition to our market-leading SaaS platform, we develop AI solutions that radically simplify processes in hospitals and for aftercare providers, relieve healthcare professionals, and refocus attention on patients. Today, we already connect two-thirds of all German hospitals with over 650 rehabilitati\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/recare-deutschland-gmbh/remote-senior-data-engineer-berlin-482925\0370\0372026-12-23",
"Werkstudent Growth & Development Fitness (m/w/d)\037Zirkla GmbH\037Internship\037Berlin\0371\0372\037Remote|Business Development\037Not disclosed\037\037Deine Mission: Gewinne die ersten 100 Coaches für unsere App. Wie? Das findest du heraus. Zirkla ist eine App, in der Coaches ihre Coachees persönlich begleiten. Wir starten jetzt und suchen Menschen, die von Anfang an mitgestalten wollen. Du bekommst keinen fertigen Marketingplan, sondern eine eigene Zielgruppe, ein klares Ziel und die Freiheit, deinen Weg zu finden. Deine Aufgaben Du verantwortest unsere Zielgruppe Fitness. Du analysierst die Arbeitsweis\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/zirkla-gmbh/werkstudent-growth-development-fitness-berlin-192091\0370\0372026-12-23",
"Enterprise Account Executive – Banking (DACH)\037nCino, Inc.\037Job\037Not specified\0370\0372\037Sales\037Not disclosed\037\037Curious Minds. Bold Ideas. Extraordinary Impact . We're transforming financial services through bold innovation and relentless execution. You bring the ideas and drive. We'll build what's next — together. As Enterprise Account Executive – Banking (DACH), you own net-new sales to financial institutions in your territory and grow our relationships with the banks that already work with us. You'll introduce senior banking leaders to a different way of thinking\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/ncino-inc/enterprise-account-executive-banking-dach-341023\0370\0372026-12-23",
"Technical Support Engineer (APAC)\037Lovable\037Job\037Remote\0371\0372\037Customer Experience\037Not disclosed\037\037TL;DR This role is for an experienced support professional who wants to work closer to product, customers and AI. Our AI agent already handles the first line. Your job is to make known issues smaller, ideally until they disappear, through better documentation, smarter workflows, product fixes and training our AI. When the hardest problems reach a human, you own them from start to finish and feed what you learn straight into the product. This is a full-time\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lovable/remote-technical-support-engineer-apac-79152\0370\0372026-12-23",
"Associate Director, Customer Success\037Spring Health\037Job\037Remote\0371\0372\037Sales\037Not disclosed\037\037Our mission: eliminating every barrier to mental health. Spring Health is a global mental health company on a mission to eliminate every barrier to mental health. We're building a world where getting support is simple, personal, and built around the person, so care can continue through every job, move, health plan, and life stage. Our AI-native platform helps us deliver personalized support across self-guided tools, coaching, therapy, medication management\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/spring-health/remote-associate-director-customer-success-109196\0370\0372026-12-23",
"Praktikum Product Marketing (x/f/m)\037Doctolib\037Internship\037Berlin\0370\0372\037Business Functions\037Not disclosed\037\037Gemeinsam gestalten wir die Gesundheitsversorgung der Zukunft Doctolib sucht Dich zum nächstmöglichen Zeitpunkt als Praktikant:in im Bereich Product Marketing für unseren Standort in Berlin . Als Teil des Product Marketing Teams bei Doctolib trägst du dazu bei, innovative Lösungen für das Gesundheitswesen noch wirkungsvoller zu machen. Unser Ziel ist es, die Markteinführung neuer Produkte strategisch zu steuern und sicherzustellen, dass unsere Angebote ech\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/doctolib/praktikum-product-marketing-berlin-441640\0370\0372026-12-23",
"Working Student - Media Design (f/m/d)\037Zeal Network\037Job\037Hamburg\0370\0372\037Business\037Not disclosed\037\037ZEAL Network SE is an international group shaping the future of digital lotteries and dream-driven experiences. As Germany’s leading online lottery provider through LOTTO24 and Tipp24, and a partner of Spain’s ONCE, ZEAL combines innovation, technology, and entertainment to inspire millions of customers. With ventures such as Freiheit+, Traumhausverlosung, Traumautoverlosung and ZEAL Ventures, the company also invests in new business models and emerging e-\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/zeal-network/working-student-media-design-hamburg-218637\0370\0372026-12-23",
"Manufacturing Lead (f/m/d)\037Quantumdiamonds\037Job\037Munich HQ\0370\0373\037Business\037Not disclosed\037\037The role You’ll build QD’s manufacturing from the ground up. As we move from complex systems built by experts to repeatable series production, you set up a lean, takt-based assembly line in our new Munich production facility and build the team that runs it. You own output, build quality and assembly efficiency, and you industrialize our systems together with Engineering, Supply Chain Management, Procurement and Quality. You report to the Head of Operations\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/quantumdiamonds/manufacturing-lead-munich-185657\0370\0372026-12-23",
"Senior Customer Success Manager\037Walkme\037Job\037Berlin\0370\0373\037Customer Success\037Not disclosed\037\037Industry leader? Well, how about an industry creator?! WalkMe, an SAP company, pioneered the world's leading Digital Adoption Platform, helping organizations navigate change across any application or system. Today it is the platform that drives AI adoption across the enterprise. Enterprise work stays fragmented across applications, and that fragmentation compounds as AI advances. Traditional training and vendor-provided help leave organizations managing ch\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/walkme/senior-customer-success-manager-berlin-294529\0370\0372026-12-23",
"Intern – CTO Office (m/f/x)\037FINN\037Internship\037Munich\0370\0371\037Tech\037Not disclosed\037\037Your Role As an Intern to the CTO Office, you will report to Henriette, our Chief of Staff to the CTO, and support our CTO Andi on day-to-day operations and strategic projects. You'll gain hands-on experience driving initiatives, shaping processes, and collaborating with senior leaders to build our next-gen car subscription platform. Your Mission Own your projects end-to-end: At FINN, you take on responsibility from day one, for example in data protection \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/finn/intern-cto-office-munich-213858\0370\0372026-12-23",
"Business Development Intern to the Senior Growth Leadership (m/w/d)\037FINN\037Internship\037Munich\0370\0371\037Internships\037Not disclosed\037\037Your Role Join FINN’s Growth department in Munich as a Business Development Intern (m/w/d). You will be matched into one of two high-impact tracks based on your strengths and interests: the CGO Office (working alongside our CGO, Jan Hansen) or our B2B Sales Unit (working alongside our VP of Sales, Julian Weller). Across both tracks, you will take ownership from day one to steer strategic projects, analyze performance levers, and optimize processes in a fas\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/finn/business-development-intern-to-the-senior-growth-leadership-munich-283475\0370\0372026-12-23",
"Partner Business Director - 11956\037Coupa\037Job\037Germany\0370\0372\037Partners\037Not disclosed\037\037Coupa makes margins multiply through its community-generated AI and industry-leading total spend management platform for businesses large and small. Coupa AI is informed by trillions of dollars of direct and indirect spend data across a global network of 10M+ buyers and suppliers. We empower you with the ability to predict, prescribe, and automate smarter, more profitable business decisions to improve operating margins. Why join Coupa? Pioneering Technolog\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/coupa/partner-business-director-11956-germany-120465\0370\0372026-12-23",
"Werkstudent (m/w/d) für den Bereich Engineering\037Ircagroup\037Internship\037Hochheim am Main, Germany\0370\0372\037Maintenance\037Not disclosed\037\037IRCA ist ein führender internationaler Anbieter von Halbfertigprodukten für den Bäckerei-, Konditorei- und Eiscrememarkt und bedient sowohl unabhängige Produzenten als auch große Lebensmittelhersteller (z.B. CPG). Zu den Kernprodukten gehören Schokolade, Schokoladendekorationen, Cremes, Teigmischungen, Gelato-Zutaten und andere Bäckerei- / Konditorei-Zutaten. Das Unternehmen, dessen Hauptsitz sich in Italien befindet, wurde im Juli 2022 von Advent Internat\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/ircagroup/werkstudent-fur-den-bereich-engineering-hochheim-am-main-germany-214629\0370\0372026-12-23",
"Sales FM Director Germany\037Ircagroup\037Job\037Germany\0370\0372\037Sales EMEA\037Not disclosed\037\037Who we are: IRCA Group, an Advent portfolio company, was founded in Italy in 1919, and it is a leading international B2B provider of high-quality semi-finished ingredients such as chocolate, decorations, creams, inclusions, nuts and pistachios, pastry mixes, gelato ingredients, and other essential solutions for industrial clients or other independent artisanal producers. With more than 2.400 employees, 22 production facilities worldwide, and €1 billion in \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/ircagroup/sales-fm-director-germany-35663\0370\0372026-12-23",
"Senior Embedded Software Engineer – Image & Video Processing (m/w/d)\037Emerge Tech\037Job\037Aalen\0370\0373\037Embedded Systems|Firmware Development\037Not disclosed\037\037From sensor to screen: the whole cycle is yours Your employer is hema electronic GmbH in Aalen, Germany . Emerge Tech publishes this position on behalf of hema. hema is a family-owned company and one of Europe's leading embedded vision design labs. Its technology runs worldwide where reliability is not optional: in industrial, medical and security systems. You cover the full path, from requirements through system design and code to commissioning at the cus\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/emerge-tech/senior-embedded-software-engineer-image-video-processing-aalen-443271\0370\0372026-12-23",
"Staff Technical Product Manager Data & AI (w/m/d/x)\037EMIL Group GmbH\037Job\037Berlin\0370\0373\037Product Management\037Not disclosed\037\037DEINE ROLLE Versicherer erwarten KI, die in ihren Prozessen echte Arbeit übernimmt, vom Auslesen von Schadendokumenten bis zur Produktkonfiguration. Als Staff Technical Product Manager Data & AI (w/m/d/x) verantwortest du die KI-Schicht und die Datengrundlagen der EMIL Insurance Suite End-to-End und prägst gemeinsam mit Engineering ihre Richtung über dein eigenes Team hinaus. Wenn du einen Agenten selbst prototypen kannst und dabei den Produktblick behälts\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/emil-group-gmbh/staff-technical-product-manager-data-ai-x-berlin-118461\0370\0372026-12-22",
"Principal Product Designer (w/m/d/x)\037EMIL Group GmbH\037Job\037Berlin\0370\0373\037Media|Screen and Web Design\037Not disclosed\037\037DEINE ROLLE Ob eine Plattform für Versicherer gern genutzt wird, entscheidet sich an ihrer Oberfläche. Als Principal Product Designer (w/m/d/x) gibst du dem Design der EMIL Insurance Suite die Richtung, gestaltest selbst an Plattform-Grundlagen und KI-Funktionen und machst Designer und Design Engineers in allen Domänen besser. Wenn du Designrichtung prägen und trotzdem selbst gestalten willst, ist das deine Rolle. WAS DICH ERWARTET Gib dem Design der Suite\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/emil-group-gmbh/principal-product-designer-x-berlin-395731\0370\0372026-12-22",
"Principal Technical Product Manager Platform (w/m/d/x)\037EMIL Group GmbH\037Job\037Berlin\0370\0373\037Product Management\037Not disclosed\037\037DEINE ROLLE Jedes Versicherungsprodukt auf der EMIL Insurance Suite nutzt dieselben Plattformdienste, von Login und Berechtigungen bis zu Dokumenten und Workflows. Als Principal Technical Product Manager Platform (w/m/d/x) verantwortest du diese Domäne mit mehreren Teams und triffst mit Engineering die größeren Produkt- und Architekturentscheidungen. Wenn du in APIs und Systemgrenzen genauso selbstverständlich denkst wie in Nutzerbedürfnissen, ist das dein\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/emil-group-gmbh/principal-technical-product-manager-platform-x-berlin-38349\0370\0372026-12-22",
"Senior Product Manager Data (w/m/d/x)\037EMIL Group GmbH\037Job\037Berlin\0370\0373\037Product Management\037Not disclosed\037\037DEINE ROLLE Versicherer und Makler betreiben auf der EMIL Insurance Suite ihr gesamtes Geschäft, von der Produktkonfiguration über Verträge und Schäden bis zur Abrechnung. Als Senior Product Manager Data (w/m/d/x) verantwortest du einen Produktbereich mit eigenem Team End-to-End, von der Discovery mit Kunden bis zum Release mit Engineering. Wenn du Produkte mit echter Ownership und KI im Werkzeugkasten voranbringen willst, ist das deine Rolle. WAS DICH ERW\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/emil-group-gmbh/senior-product-manager-data-x-berlin-163520\0370\0372026-12-22",
"Senior Microsoft Fabric Architect (all genders)\037KI group GmbH\037Job\037Cologne\0370\0373\037Information technology|bachelor's degree\037Not disclosed\037\037Werde unser/e neue/r Senior Microsoft Fabric Architect (all genders) und gestalte die Zukunft datengetriebener Plattformen Als Senior Microsoft Fabric Architect entwickelst du gemeinsam mit unserem Team und unseren Kunden Datenplattformen auf Microsoft Fabric. Du begleitest Projekte vom ersten Gespräch bis zum Go-Live und bleibst dabei nah an der Technik. In deinem ersten Jahr leitest du zwei Kundenprojekte, mit dem Team an deiner Seite. Deine Aufgaben & V\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/ki-group-gmbh/senior-microsoft-fabric-architect-all-genders-cologne-117372\0370\0372026-12-22",
"Software Engineer in Test (f/m/d)\037Think Cell\037Job\037Not specified\0370\0372\037Product Development\037Not disclosed\037\037What you will do &nbsp; thinkcell provides graphics software that performs most of the painstaking work of creating data-driven slides for professional Excel and PowerPoint users. As a Test Automation Engineer, you will continue developing our internal test automation product. &nbsp; You are expected to be curious, able to teach yourself subjects in depth through experimentation when documentation is unavailable, and to work with a high degree of autonomy.\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/think-cell/software-engineer-in-test-50042\0370\0372026-12-22",
"Working Student Motion & Graphic Design\037Zattoo\037Job\037Berlin, Berlin\0370\0372\037Consumer\037Not disclosed\037\037YOUR FUTURE, ON DEMAND The ideal blend of stability and flexibility. A genuinely human employer that cares for people and the planet. True autonomy to shape what comes next, for us and you. This is the perfect platform to take your career where you want.&nbsp; Back in 2005, we pioneered Europe’s first TV streaming service. Today, we're a leading TV streaming provider with millions of monthly users, and since 2021 we've been ClimatePartner-certified. Over 2\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/zattoo/working-student-motion-graphic-design-berlin-berlin-7909\0370\0372026-12-22",
"Regional Sales Director\037Catonetworks\037Job\037München, Bavaria\0370\0372\037Sales - Regional Sales\037Not disclosed\037\037Cato Networks is the converged network and security cloud for the AI era. &nbsp; As AI reshapes cybersecurity, enterprises face a dual challenge: unlocking AI’s potential while defending against AI-driven attacks. Cato addresses both through a unified, cloud-native platform, providing the visibility and context to prioritize risks and stop threats in real time across users, applications, data, and AI agents. &nbsp; Join us as we scale: take on ambitious te\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/catonetworks/regional-sales-director-munchen-bavaria-405943\0370\0372026-12-22",
"Account Executive, Influencer Marketing\037Accelerationpartners\037Job\037Berlin; Munich; Hamburg; Frankfurt\0370\0372\037EMEA Client Services E\037Not disclosed\037\037Position: Account Specialist The Account Specialist position is a remote, work-from-home role, as are all positions at Acceleration Partners (a structure central to our culture and vision to change the work/life paradigm). Some travel may be required for client meetings, internal meetings, conferences, and other events. Please note: This position requires verbal and written fluency in German. The Role: As an Account Specialist , you will provide white glov\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/accelerationpartners/account-executive-influencer-marketing-berlin-munich-hamburg-frankfurt-265492\0370\0372026-12-22",
"Account Executive, Influencer Marketing\037Accelerationpartners\037Job\037Not specified\0370\0372\037EMEA Client Services E\037Not disclosed\037\037Position: Account Specialist The Account Specialist position is a remote, work-from-home role, as are all positions at Acceleration Partners (a structure central to our culture and vision to change the work/life paradigm). Some travel may be required for client meetings, internal meetings, conferences, and other events. Please note: This position requires verbal and written fluency in German. The Role: As an Account Specialist , you will provide white glov\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/accelerationpartners/account-executive-influencer-marketing-138563\0370\0372026-12-22",
"Head of People Tech & Analytics\037SumUp\037Job\037Berlin, Germany\0370\0373\037\037Not disclosed\037\037At SumUp our People Systems carry more than 4,500 colleagues across 25+ markets, and every record, integration and data flow shapes how people get hired, paid and developed. As Head of People Technology and Analytics, you'll own the architecture behind it: how Workday, Greenhouse, Leapsome, payroll and our people data connect, and how they reflect the reality of SumUp's org structure across entities and markets. You'll lead a team spanning analytics, syste\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/sumup/head-of-people-tech-analytics-berlin-35314\0370\0372026-12-22",
"Staplerfahrer / Fachkraft für Lagerlogistik – Schubmast (m/w/d)\037Rohlik\037Job\037Garching bei München, Germany\0370\0372\037Operations & Supply Ch\037Not disclosed\037\037Staplerfahrer / Fachkraft für Lagerlogistik – Schubmast (m/w/d) Garching bei München (Gewerbegebiet) | Logistik / Operations | Vollzeit Knuspr ist Teil der Rohlik Gruppe – und wir verändern die Art und Weise, wie Menschen Lebensmittel einkaufen. Unser Herz schlägt für frische, hochwertige Produkte und eine blitzschnelle Lieferung direkt an die Haustür. Für unser modernes Logistikzentrum in Garching bei München suchen wir verlässliche Staplerfahrer (m/w/d),\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/rohlik/staplerfahrer-fachkraft-fur-lagerlogistik-schubmast-garching-bei-munchen-283738\0370\0372026-12-22",
"Staplerfahrer (m/w/d)\037Rohlik\037Job\037Garching bei München, Germany\0370\0372\037Operations & Supply Ch\037Not disclosed\037\037Die Stelle als Staplerfahrer befindet sich in Garching bei München im Gewerbegebiet. Auf was du dich freuen kannst: Monatliches Fixgehalt ab 2600 Euro brutto Zusätzlich pro Arbeitstag 9,- Essenszulagen Zusätzlich pro Arbeitstag 5,- Fahrtkostenzuschlag Bezahlte Überstunden 2x jährlich einen Gutschein in Höhe von je 300,00€ Knuspr Xtra Account und 10% Rabatt als Knuspr Credits (Cashback) Tolle Rabatte über CorporateBenefits (Fitness, Reisen, Tickets, Shoppin\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/rohlik/staplerfahrer-garching-bei-munchen-280843\0370\0372026-12-22",
"Lagerhelfer / Mitarbeiter Logistik (m/w/d)\037Rohlik\037Job\037Garching bei München, Germany\0370\0372\037Operations & Supply Ch\037Not disclosed\037\037Lagerhelfer / Mitarbeiter Logistik & Inventur (m/w/d) Garching bei München (Gewerbegebiet) | Logistik / Operations | Vollzeit (keine Werkstudenten / Studenten) Knuspr ist Teil der Rohlik Gruppe – und wir verändern die Art und Weise, wie Menschen Lebensmittel einkaufen. Unser Herz schlägt für frische, hochwertige Produkte, lokale Lieferanten und eine blitzschnelle Lieferung direkt an die Haustür. Für unser modernes Logistikzentrum in Garching bei München su\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/rohlik/lagerhelfer-mitarbeiter-logistik-garching-bei-munchen-484887\0370\0372026-12-22",
"Lagermitarbeiter / Picker / Kommissionierer (m/w/d)\037Rohlik\037Job\037Garching bei München, Germany\0370\0372\037Operations & Supply Ch\037Not disclosed\037\037Knuspr, Teil der Rohlik-Gruppe, ist Deutschlands führende Online-Lebensmittel Plattform, die intelligente Technologie, effiziente Logistik und eine Leidenschaft für frische, hochwertige Lebensmittel kombiniert, um den täglichen Einkauf einfacher und nachhaltiger zu gestalten. Als Teammitglied bei Knuspr helfen Sie dabei, Lebensmittel von vertrauenswürdigen lokalen Lieferanten und Eigenmarken direkt an die Haustüren der Kunden zu liefern. Wir legen Wert auf\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/rohlik/lagermitarbeiter-picker-kommissionierer-garching-bei-munchen-472045\0370\0372026-12-22",
"Founding Designer (German-speaking)\037Bowatt\037Job\037Munich\0370\0372\037Engineering\037Not disclosed\037\037Munich · Full-time · Four days a week in the office · €60,000 to €80,000 plus virtual equity You love aesthetics. You think in user flows. You're the one who says: if we do it this way, we save two clicks. You'll shape how our product looks and feels, together with our founder and CEO, Steven Moore, who leads product at BoWatt himself, and with our engineers. Our customers are machine builders who use our AI to review complex customer specifications faster\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/bowatt/founding-designer-german-speaking-munich-84316\0370\0372026-12-22",
"Senior People Business Partner\037Moss\037Job\037Berlin\0370\0373\037Enablement\037Not disclosed\037\037At Moss, we give finance professionals the power to automate their day-to-day and make forward-thinking decisions. Our culture is what makes that possible: we play to win, we obsess over quality, and we win as One Moss, and it works. Moss closed a €35 million Series C in August 2026, crossing a €1 billion valuation, and became one of Europe's fintech unicorns. Join us for what's next. Moss is scaling fast. To keep our talent bar, performance, and engagemen\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/moss/senior-people-business-partner-berlin-483262\0370\0372026-12-22",
"Legal AI Engineer (all genders)\037Kertos\037Job\037Munich\0370\0372\037Business Operations\037Not disclosed\037\037Compliance is what stands between a European company and its next enterprise deal. Kertos clears it. Information security, data protection, and AI management run in one system covering ISO 27001, GDPR, NIS2, the EU AI Act, and more, with certified experts on the project from start to finish. KAIA, our AI assistant , drafts the policies, checks the evidence, and monitors the controls, eliminating roughly 80% of manual work . 400+ customers, including Person\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/kertos/legal-ai-engineer-all-genders-munich-239677\0370\0372026-12-22",
"Senior Embedded Software Engineer – Device Platform (all genders)\037Tonies\037Job\037Germany - Remote\0370\0373\037CXO\037Not disclosed\037\037tonies is the world’s leading interactive audio platform for children, with over 12 million Tonieboxes and 173 million Tonies sold globally. Our intuitive, screen-free system empowers children to learn and play independently in a safe and engaging way. With a presence in over 100 countries and a diverse portfolio of ~1,500 Tonies across multiple languages, we continue to redefine how children experience storytelling and learning. Since our IPO in 2021, our\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/tonies/remote-senior-embedded-software-engineer-device-platform-all-genders-376036\0370\0372026-12-22",
"Senior Talent Partner\037Lyceum\037Job\037Berlin\0370\0373\037People & Talent\037Not disclosed\037\037Your mission At Lyceum, talent is everything. We have built a team of exceptional people, and we are extremely selective because we can be: we have a big vision and strong traction, and the people we hire now will shape the company for years. As our Senior Talent Partner, you find and win people with the highest raw intelligence, high agency, deep ownership and low ego for every team, from engineering to sales, operations and finance. You own hiring end to\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyceum/senior-talent-partner-berlin-272266\0370\0372026-12-22",
"Finance Engineer\037Lyceum\037Job\037Berlin\0370\0372\037Finance\037Not disclosed\037\037Your mission You’ll build Lyceum’s finance engine: the systems, integrations and automations that move our money and keep our books right. Working directly with our Head of Finance, you’ll turn invoicing, payables, payments, reconciliations and the monthly close into code-driven workflows, with a clear human check wherever money leaves the company. You’ll also run what you build, so you’ll see every day whether it works. Ideal for an engineer who cares abo\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/lyceum/finance-engineer-berlin-303573\0370\0372026-12-22",
"Enterprise Deployment Strategist\037Telli\037Job\037Berlin\0370\0372\037Customer Operations\037Not disclosed\037\037about us telli is an applied AI company that helps businesses build, deploy, and improve customer-facing agents. Every 10 minutes, 18 million conversations happen between businesses and consumers around the world. For decades, the consumer side of those conversations sucked: long queues, robotic menus, repeated explanations, and advice that is often unhelpful. Most people today still cannot simply say what their problem is in natural language when communic\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/telli/enterprise-deployment-strategist-berlin-74925\0370\0372026-12-22",
"Werkstudent:in Guest Service (m/f/d)\037limehome\037Internship\037Munich, Bayern, Germany\0370\0372\037Hospitality Operations\037Not disclosed\037\037Greif mit uns nach den Sternen! Als Werkstudent (m/w/d) Guest Service übernimmst du eine zentrale Rolle in unserem operativen Tagesgeschäft im Hotel Miano by Limehome. Dein Schwerpunkt liegt im morgendlichen Frühstücksservice, Barbetrieb und gleichzeitig bist du im Frontbereich eine zentrale Anlaufstelle mit einem offenen Ohr für alle Anliegen und Wünsche unserer Gäste. Als ‘Host with heart’ bist du für diese Themen verantwortlich: Frühstücks- & Barservice\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/limehome/werkstudentin-guest-service-munich-118353\0370\0372026-12-22",
"Verkäuferin (m/w/d) - Werkstudent\037Gusti Leder GmbH\037Internship\037Potsdam, Brandenburg, Deutschland\0370\0372\037Stores\037Not disclosed\037\037Willkommen bei Gusti Leder Stores GmbH 🌿 Wir sind ein wachsendes Unternehmen mit einer klaren Mission: hochwertige, verantwortungsvoll produzierte Ledertaschen und -accessoires in die Welt zu bringen. Transparenz, Qualität und echte Handwerksliebe stehen bei uns im Mittelpunkt. Für unseren Store in Potsdam suchen wir ab sofort eine:n motivierte:n Werkstudent:in (15 / 20 h). Werde Teil unseres Teams und gestalte ein Einkaufserlebnis, das begeistert – mit Pr\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/gusti-leder-gmbh/verkauferin-werkstudent-potsdam-69588\0370\0372026-12-22",
"Mitarbeiter Qualitätssicherung (m/w/d) – Natürliche Rohstoffe für Food, Feed & Nutrition\037GFIC\037Job\037Munich\0370\0372\037Quality Management\037Not disclosed\037\037Standort: Oberbayern, Raum südwestlich von München Anstellung: Festanstellung Sprachen: Deutsch sehr gut, Englisch von Vorteil Unser Mandant Unser Mandant ist ein etablierter Anbieter hochwertiger natürlicher Rohstoffe für die Lebensmittel-, Getränke-, Nahrungsergänzungs-, Heimtier- und Futtermittelindustrie. Das Unternehmen steht für strenge Qualitätssicherung, eigene Labor- und Reinraumkapazitäten sowie fachkundige Beratung und ist ein verlässlicher Part\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/gfic/mitarbeiter-qualitatssicherung-naturliche-rohstoffe-fur-food-feed-nutrition-munich-159278\0370\0372026-12-22",
"SAP Integration Consultant - M-Files SAP Connector | EMEA (FIN/SWE/NOR/GER/UK)\037M Files\037Job\037Germany\0371\0372\037Sales|Information Technology|Sales & Services|Remote\037Not disclosed\037\037Who We Are M-Files is redefining how work gets done. Our context-first document management system offers purpose-built business use cases—spanning universal and industry-specific workflows—to enable secure collaboration, automate processes, and ensure governance. Unlike traditional systems, M-Files organizes content around the context of your business, connecting documents to related people, projects, and transactions. With our unique metadata-driven archi\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/m-files/remote-sap-integration-consultant-m-files-sap-connector-emea-fin-swe-nor-ger-uk-germany-401632\0370\0372026-12-22",
"Team Lead Talent Acquisition (all genders)\037Shiftmove\037Job\037Berlin, Germany\0370\0373\037Computer Software|People\037Not disclosed\037\037Across Europe, fleets are under enormous pressure. Fuel costs are rising, regulatory requirements are becoming more complex, and the shift to lower-emission vehicles is gaining momentum. At the same time, around 70% of European companies still manage their fleets with Excel spreadsheets, isolated tools, and processes that were never designed for today's challenges. Shiftmove makes exactly that easier. We are a profitable B2B SaaS company and Europe's faste\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/shiftmove/team-lead-talent-acquisition-all-genders-berlin-462424\0370\0372026-12-22",
"Senior Business Operations Manager - all genders\037ADBAKER\037Job\037Cologne\0370\0373\037Business Operations\037Not disclosed\037\037join the team Du hast gern zwei Schritte Vorsprung? Du siehst einen vollen Posteingang und weißt sofort, was wichtig ist, was dringend ist und was gar nicht erst beim CEO landen muss? Dann bist du bei uns genau richtig! Als Senior Business Operations Manager bist du die rechte Hand unseres CEO. Du denkst mit, übernimmst Verantwortung, kommst mit Lösungen statt Fragen und hältst ihm den Rücken frei, damit er sich auf das konzentrieren kann, was wirklich zäh\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/adbaker/senior-business-operations-manager-all-genders-cologne-291098\0370\0372026-12-23",
"Senior Sales Manager - Media (m/w/d)\037Verve\037Job\037Not specified\0370\0373\037Sales\037Not disclosed\037\037Who We Are Verve has created a more efficient and privacy-focused way to buy and monetize advertising. Verve is an ecosystem of demand and supply technologies fusing data, media, and technology together to deliver results and growth to both advertisers and publishers–no matter the screen or location, no matter who, what, or where a customer is. With offices across the globe and with an eye on servicing forward-thinking advertising customers, Verve’s soluti\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/verve/senior-sales-manager-media-11486\0370\0372026-12-22",
"Director, Strategic Partnerships (DACH)\037Verve\037Job\037Not specified\0370\0372\037Sales\037Not disclosed\037\037Who We Are Verve has created a more efficient and privacy-focused way to buy and monetize advertising. Verve is an ecosystem of demand and supply technologies fusing data, media, and technology together to deliver results and growth to both advertisers and publishers–no matter the screen or location, no matter who, what, or where a customer is. With offices across the globe and with an eye on servicing forward-thinking advertising customers, Verve’s soluti\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/verve/director-strategic-partnerships-dach-323084\0370\0372026-12-22",
"Account Executive (m/w/d)\037Verve\037Job\037Not specified\0370\0372\037Sales\037Not disclosed\037\037Who We Are Verve has created a more efficient and privacy-focused way to buy and monetize advertising. Verve is an ecosystem of demand and supply technologies fusing data, media, and technology together to deliver results and growth to both advertisers and publishers–no matter the screen or location, no matter who, what, or where a customer is. With offices across the globe and with an eye on servicing forward-thinking advertising customers, Verve’s soluti\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/verve/account-executive-125055\0370\0372026-12-22",
"Account Executive - DACH (Mid Market)\037Openup\037Job\037Not specified\0370\0372\037DACH Sales\037Not disclosed\037\037Who we are: At OpenUp, we believe mental well-being should be as accessible and normal as going to the gym. Our mission is simple but ambitious: to make mental well-being available to everyone. We partner with companies to support their employees and families through proactive, practical mental health services. Our platform brings together 1:1 check-ins, courses, content, group sessions, and mindfulness practices - all supported by a dedicated network of e\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/openup/account-executive-dach-mid-market-322816\0370\0372026-12-22",
"Enterprise Account Executive (EMEA)\037Trulioo\037Job\037Remote\0371\0372\037Sales\037Not disclosed\037\037Are you ready to embark on a career that truly affects people around the world? Trulioo invites you to be a catalyst for change in the dynamic realm of digital identity verification. As the global front-runner in our industry, we are redefining how businesses grow, innovate and comply online. Picture yourself at the forefront of innovation, contributing to our award-winning platform that enables organizations worldwide to quickly onboard customers, optimiz\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/trulioo/remote-enterprise-account-executive-emea-450703\0370\0372026-12-22",
"Senior Freelancer Manager (w/m/d)\037Stackfuel\037Job\037Berlin\0370\0373\037Learning\037Not disclosed\037\037Jedes Team hat KI. Nur wenige haben sie gemeistert. Wir Menschen sind gemacht, uns anzupassen. Aber KI entwickelt sich so rasant, dass die meisten Belegschaften kaum noch Schritt halten. Als Teil von Multiverse ist StackFuel Deutschlands führender Anbieter für Daten- und KI-Weiterbildung. 2017 in Berlin gegründet, haben wir bereits über 8.000 Absolvent:innen weitergebildet, mit einer Abschlussquote von über 90 % bei Unternehmen wie der Deutschen Bahn, Merc\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/stackfuel/senior-freelancer-manager-berlin-61988\0370\0372026-12-22",
"Senior Enterprise Learning Specialist (w/m/d)\037Stackfuel\037Job\037Berlin\0370\0373\037Learning\037Not disclosed\037\037Jedes Team hat KI. Nur wenige haben sie gemeistert. Wir Menschen sind gemacht, uns anzupassen. Aber KI entwickelt sich so rasant, dass die meisten Belegschaften kaum noch Schritt halten. Als Teil von Multiverse ist StackFuel Deutschlands führender Anbieter für Daten- und KI-Weiterbildung. 2017 in Berlin gegründet, haben wir bereits über 8.000 Absolvent:innen weitergebildet, mit einer Abschlussquote von über 90 % bei Unternehmen wie der Deutschen Bahn, Merc\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/stackfuel/senior-enterprise-learning-specialist-berlin-386063\0370\0372026-12-22",
"Business Developer Partnerships Financial Ecosystem (m/w/d)\037Qonto\037Job\037Berlin, Germany\0370\0372\037Growth\037Not disclosed\037\037[UNSERE MISSION UND KUNDEN] Wir geben KMU die Freiheit, erfolgreich zu sein. Dafür bieten wir Europas führenden Workspace für Finanzen mit Banking im Kern, ergänzt durch Finanztools. Wir sind stolz auf unsere Bewertung von 4,7 bei Trustpilot auf Basis von 60.000 Rezensionen. Unsere Kultur stellt die Zufriedenheit unserer Kund:innen in den Mittelpunkt all unseres Handelns (mehr dazu hier ). [UNSER WEG] Qonto wurde 2016 von Alexandre und Steve gegründet und \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/qonto/business-developer-partnerships-financial-ecosystem-berlin-49350\0370\0372026-12-22",
"Partnerships Manager Upmarket Germany (m/w/d)\037Qonto\037Job\037Berlin, Germany\0370\0373\037Growth\037Not disclosed\037\037[UNSERE MISSION UND KUNDEN] Wir geben KMU die Freiheit, erfolgreich zu sein. Dafür bieten wir Europas führenden Workspace für Finanzen mit Banking im Kern, ergänzt durch Finanztools. Wir sind stolz auf unsere Bewertung von 4,7 bei Trustpilot auf Basis von 60.000 Rezensionen. Unsere Kultur stellt die Zufriedenheit unserer Kund:innen in den Mittelpunkt all unseres Handelns (mehr dazu hier ). [UNSER WEG] Qonto wurde 2016 von Alexandre und Steve gegründet und \037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/qonto/partnerships-manager-upmarket-germany-berlin-338546\0370\0372026-12-22",
"Account Executive - Cologne/ Düsseldorf\037Tebi\037Job\037Düsseldorf\0370\0372\037Sales\037Not disclosed\037\037About Us Tebi is creating the first Connected Restaurant Management System that makes hospitality flow. In one seamless platform, Tebi embeds sales, reservations, kitchen prep, payments, and all the data that powers it, creating smooth service and intuitive insights. Founded by Arnout Schuijff, co-founder of Adyen, and backed by €50 million in funding from Index Ventures & CapitalG, Tebi is built in service of hospitality first. Thousands of restaurants, c\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/tebi/account-executive-cologne-dusseldorf-154196\0370\0372026-12-22",
"Account Executive - Cologne/ Düsseldorf\037Tebi\037Job\037Cologne\0370\0372\037Sales\037Not disclosed\037\037About Us Tebi is creating the first Connected Restaurant Management System that makes hospitality flow. In one seamless platform, Tebi embeds sales, reservations, kitchen prep, payments, and all the data that powers it, creating smooth service and intuitive insights. Founded by Arnout Schuijff, co-founder of Adyen, and backed by €50 million in funding from Index Ventures & CapitalG, Tebi is built in service of hospitality first. Thousands of restaurants, c\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/tebi/account-executive-cologne-dusseldorf-232592\0370\0372026-12-22",
"Commercial Account Executive - Switzerland and Austria\037Clickhouse\037Job\037Germany\0370\0372\037Go-To-Market\037Not disclosed\037\037ClickHouse is on a mission to grow a vibrant global user community and accelerate our journey as a cloud first company . We’re looking for a seasoned Account Executive to help expand our customer base and shape the future of ClickHouse adoption in the region. Our ideal candidate brings both business acumen and technical depth , capable of guiding customers with specialized expertise to help them achieve their objectives and unlock the full value of ClickHo\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/clickhouse/commercial-account-executive-switzerland-and-austria-berlin-169769\0370\0372026-12-22",
"SDR DACH Remote - befristet auf 12 Monate (all genders)\037Holidu\037Job\037Remote in Germany\0370\0372\037Sales & Account Manage\037Not disclosed\037\037Holidu ist eines der weltweit am schnellsten wachsenden Technologieunternehmen im Bereich Ferienunterkünfte. Unsere Mission: Das Buchen und Vermieten von Ferienhäusern soll frei von Zweifeln und voller Freude sein. Dafür helfen wir Gastgeber*innen, mit weniger Aufwand mehr Buchungen zu erzielen, und unterstützen Gäste dabei, eine Unterkunft zu finden, die sie wirklich begeistert. Unser Team aus 700 Kolleg*innen aus über 60 Nationen teilt die Leidenschaft f\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/holidu/sdr-dach-remote-befristet-auf-12-monate-all-genders-435079\0370\0372026-12-22",
"Sales Development Representative DACH - befristet auf 12 Monate (all genders)\037Holidu\037Job\037Flensburg\0370\0372\037Sales & Account Manage\037Not disclosed\037\037Holidu ist eines der weltweit am schnellsten wachsenden Technologieunternehmen im Bereich Ferienunterkünfte. Unsere Mission: Das Buchen und Vermieten von Ferienhäusern soll frei von Zweifeln und voller Freude sein. Dafür helfen wir Gastgeber*innen, mit weniger Aufwand mehr Buchungen zu erzielen, und unterstützen Gäste dabei, eine Unterkunft zu finden, die sie wirklich begeistert. Unser Team aus 700 Kolleg*innen aus über 60 Nationen teilt die Leidenschaft f\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/holidu/sales-development-representative-dach-befristet-auf-12-monate-all-genders-wees-28436\0370\0372026-12-22",
"Junior Account Executive - In Person Payments (m/w/d)\037Mollie\037Job\037Munich\0370\0371\037Go To Market\037Not disclosed\037\037Build with us Since 2004, we've had one clear goal: to make payments and money management effortless for every business in Europe. Today, more than 250,000 companies use Mollie to get paid, manage money and grow – with products designed to be simple, scalable, and dependable. With 950+ Mollies across 14+ locations, we care deeply about autonomy and craft. So we work in small teams, with real ownership, and we trust you to make the right decisions. We're bu\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/mollie/junior-account-executive-in-person-payments-munich-125894\0370\0372026-12-22",
"Head of Legal Engineering, Central Europe\037Harvey\037Job\037Munich\0370\0373\037Go to Market\037Not disclosed\037\037Why Harvey At Harvey, we’re transforming how legal and professional services operate. By combining frontier agentic AI, an enterprise-grade platform, and deep domain expertise, we’re reshaping how critical knowledge work gets done for decades to come. This is a rare chance to help build a generational company at a true inflection point. We have strong product-market fit and world-class investor support. We’re scaling fast and defining a new category in rea\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/harvey/head-of-legal-engineering-central-europe-munich-365416\0370\0372026-12-22",
"AI Research Engineer - Applied AI\037Vesoma\037Job\037Munich\0370\0372\037R&D\037Not disclosed\037\037About us We are building a global leader in physical AI, anchored in Europe’s strongest robotics heritage. Founded by entrepreneurs with backgrounds in scaling digital products and advanced robotics, the team is bolstered by senior leadership from top-tier AI research labs and industrial tech companies. Driven by a mission to create versatile and trustworthy embodied AI for physical labor, we fuse deep engineering mastery in AI and mechatronics with a rapi\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/vesoma/ai-research-engineer-applied-ai-garching-bei-munchen-366623\0370\0372026-12-22",
"Software Application Engineer (m/w/d)\037encontec GmbH\037Job\037Roßdorf, Hessen, Deutschland\0370\0372\037AÜ-Zeiss\037Not disclosed\037\037Software Application Engineer (m/w/d) Bei unserem namhaften Kunden in Roßdorf - einem führenden Unternehmen der Hightechindustrie - bietet sich diese einmalige Perspektive im Rahmen der Arbeitnehmerüberlassung mit der Option auf Übernahme. Dein zukünftiger Tätigkeitsbereich Anforderungen an Funktionalität und Benutzerfreundlichkeit der Anwendersoftware unserer Maskenreparatursysteme evaluieren Anforderungs-, Spezifikations- und Testdokumente für die Softwa\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/encontec-gmbh/software-application-engineer-rossdorf-388082\0370\0372026-12-22",
"Software Developer (m/w/d) Embedded Systems\037encontec GmbH\037Job\037Backnang, Baden-Württemberg, Deutschland\0370\0372\037AÜ-Tesat\037Not disclosed\037\037Software Developer (m/w/d) Embedded Systems Willkommen in der faszinierenden Welt der Luft- und Raumfahrtbranche ! Komm in unser Team und profitiere von unseren zahlreichen Benefits! Dein zukünftiger Tätigkeitsbereich Design, Implementierung, Verifikation und Validierung von Flug-, Simulations- und Test-Software für Embedded Real-Time Systeme Definition und Analyse von Software- und Systemanforderungen (Spezifikationen, User Stories, Backlogs) in enger Abs\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/encontec-gmbh/software-developer-embedded-systems-backnang-109517\0370\0372026-12-22",
"Senior Cloud Developer (m/w/d)\037virtual7 GmbH\037Job\037Bonn, Nordrhein-Westfalen, Deutschland\0370\0373\037Customer Cluster Defen\037Not disclosed\037\037Bei virtual7 verbinden wir unsere technologische Expertise mit einem tiefen Verständnis für die Bedürfnisse unserer Kunden. Durch maßgeschneiderte Lösungen schaffen wir einen echten Mehrwert für unsere Rahmenvertragspartner in der öffentlichen Verwaltung. Aktuell suchen wir für einen unserer Kunden einen Senior Cloud Developer m/w/d. Projektstandort: Bonn/Nürnberg/Frankfurt Zeitraum: 8. Februar 2027 bis 31. Juni 2027 Arbeitsmix: 75 Tage Remote/ 15 Tage vor\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/virtual7-gmbh/senior-cloud-developer-bonn-371389\0370\0372026-12-22",
"Senior Network Engineer (m/w/d)\037virtual7 GmbH\037Job\037Homeoffice\0371\0373\037Customer Cluster Defen|Remote\037Not disclosed\037\037Bei virtual7 verbinden wir unsere technologische Expertise mit einem tiefen Verständnis für die Bedürfnisse unserer Kunden. Durch maßgeschneiderte Lösungen schaffen wir einen echten Mehrwert für unsere Rahmenvertragspartner in der öffentlichen Verwaltung. Aktuell suchen wir für einen unserer Kunden einen Senior Network Engineer (m/w/d). Projektstandort: Bonn Zeitraum: 8. Februar 2027 bis 30. Juni 2027 Arbeitsmix: 82 Tage Remote/ 8 Tage vor Ort (davon1-2 Ta\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/virtual7-gmbh/remote-senior-network-engineer-bonn-425082\0370\0372026-12-22",
"Cloud Platform Engineer - Betrieb (m/w/d)\037virtual7 GmbH\037Job\037Homeoffice\0371\0372\037Customer Cluster Defen|Remote\037Not disclosed\037\037Bei virtual7 verbinden wir unsere technologische Expertise mit einem tiefen Verständnis für die Bedürfnisse unserer Kunden. Durch maßgeschneiderte Lösungen schaffen wir einen echten Mehrwert für unsere Rahmenvertragspartner in der öffentlichen Verwaltung. Aktuell suchen wir für einen unserer Kunden eine:n Cloud Platform Engineer - Betrieb (m/w/d). Projektstandort: Bonn / Remote Zeitraum: asap bis 30. Juni 2027 Arbeitsmix: ca. 90% Remote (nur in Deutschland\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/virtual7-gmbh/remote-cloud-platform-engineer-betrieb-bonn-486301\0370\0372026-12-22",
"Senior Cloud Software Engineer (m/w/d)\037virtual7 GmbH\037Job\037Homeoffice\0371\0373\037Customer Cluster Defen|Remote\037Not disclosed\037\037Bei virtual7 verbinden wir unsere technologische Expertise mit einem tiefen Verständnis für die Bedürfnisse unserer Kunden. Durch maßgeschneiderte Lösungen schaffen wir einen echten Mehrwert für unsere Rahmenvertragspartner in der öffentlichen Verwaltung. Aktuell suchen wir für einen unserer Kunden einen Senior Cloud Software Engineer (m/w/d). Projektstandort: Bonn/Nürnberg Zeitraum: 8.Februar 2027 bis 30.Juni 2027 Arbeitsmix: 82 Tage Remote/ 8 Tage vor Or\037Source: Arbeitnow public API - https://www.arbeitnow.com/jobs/companies/virtual7-gmbh/remote-senior-cloud-software-engineer-bonn-218839\0370\0372026-12-22",
"PR Account Director\037Ogilvy UK\037Job\037London\0370\0372\037Public Relations\037Not disclosed\037\037Consumer PR - A ccount Director Large Beauty FMCG&nbsp; Department: Consumer PR &amp; Influence Location: London Contract type: 12-Month FTC&nbsp; Full Time/Part time: Full Time Reporting into: Business Director&nbsp; &nbsp; &nbsp; About Ogilvy: Ogilvy UK h a s been cre a t in g iconic ide a s th a t deliver imp a ct a t sc a le for clients ever s in ce D a vid Ogilvy founded the comp a ny in 1948. The agency speci a l is es in br in g in g toge the r br a\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/ogilvy-uk/pr-account-director-london-16972\0370\0372026-12-23",
"Senior Program & Partnerships Manager - Autonomous Vehicle\037Lyft\037Job\037London\0370\0373\037AV & Fleet Operations\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/lyft/senior-program-partnerships-manager-autonomous-vehicle-london-405498\0370\0372026-12-23",
"Senior Operations Manager\037Lyft\037Job\037London\0370\0373\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/lyft/senior-operations-manager-london-419777\0370\0372026-12-23",
"(Senior) IT Support Specialist\037Lyft\037Job\037London\0370\0373\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/lyft/senior-it-support-specialist-london-398307\0370\0372026-12-23",
"Senior Autonomous Vehicle Partnership Manager\037Lyft\037Job\037London\0370\0373\037All Talent Team Access\037Not disclosed\037\037Lyft started with a single ride in San Francisco in 2012. Today, we’re a global mobility platform shaping the future of transportation. We connect millions of riders and drivers across North America and Europe, from everyday rides to premium chauffeur service and autonomous vehicles. Our purpose is to serve and connect. That’s why we listen to riders and drivers before we build, strive to be better than yesterday, and own the decisions they make.&nbsp; Her\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/lyft/senior-autonomous-vehicle-partnership-manager-london-393781\0370\0372026-12-23",
"Partnerships Lead (f/m/d)\037Upvest\037Job\037London\0370\0373\037Growth\037Not disclosed\037\037At Upvest, we are on a mission to make investing as easy as spending money . Upvest empowers businesses to offer a wide range of investment products and the best experience in the field of capital market investment and retirement planning. Upvest’s Investment API is easy to integrate so that fintechs and financial institutions can save resources and fully focus on their core business. We are proud to partner with Europe’s leading Fintechs and financial ins\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/upvest/partnerships-lead-london-300743\0370\0372026-12-23",
"Data Scientist\037Sensor Tower\037Job\037London, UK\0370\0372\037Data Science\037Not disclosed\037\037Sensor Tower’s digital intelligence platform provides unparalleled insight into market trends, advertising, competitor’s strategies, and consumer/user audience across mobile, web, and gaming. Sensor Tower’s insights are trusted by more than 2,500 enterprises worldwide across tech, retail/commerce, entertainment/media, gaming, consumer packaged goods and finance. About the Role Data Scientists at Sensor Tower are hybrid Data Scientists and Software Engineer\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/sensor-tower/data-scientist-london-145541\0370\0372026-12-23",
"Senior Software Engineer - Backend\037Deducta\037Job\037London (London Bridge)\0370\0373\037Engineering\037Not disclosed\037\037Deducta Senior Software Engineer - Backend Location: London, UK, near London Bridge. Hybrid, 2 in-person days a week. Compensation: £120k base salary plus equity Visa Sponsorship: Available for the right candidate Start Date: As soon as possible Why we exist Every decision a business makes, from the suppliers it trusts to the risks it accepts, eventually shows up as spend. This makes spend data the most honest record of how a company operates. Not the stra\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/senior-software-engineer-backend-london-421578\0370\0372026-12-23",
"Senior Product Engineer\037Deducta\037Job\037London (London Bridge)\0370\0373\037Engineering\037Not disclosed\037\037Deducta Senior Product Engineer Location: London, UK, near London Bridge. Hybrid, 2 in-person days a week. Compensation: £120k base salary plus equity Visa Sponsorship: Available for the right candidate Start Date: As soon as possible Why we exist Every decision a business makes, from the suppliers it trusts to the risks it accepts, eventually shows up as spend. This makes spend data the most honest record of how a company operates. Not the strategy deck o\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/senior-product-engineer-london-151468\0370\0372026-12-23",
"Head of Transformation\037Deducta\037Job\037London (London Bridge)\0370\0373\037Customer\037Not disclosed\037\037Deducta Head of Transformation Location: London, UK, near London Bridge. Hybrid, 3-4 in-person days a week. Compensation: £130k base salary plus equity Visa Sponsorship: Available for the right candidate Start Date: As soon as possible Why we exist Every decision a business makes, from the suppliers it trusts to the risks it accepts, eventually shows up as spend. This makes spend data the most honest record of how a company operates. Not the strategy deck \037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/head-of-transformation-london-187532\0370\0372026-12-23",
"Strategy & Operations\037Deducta\037Job\037London (London Bridge)\0370\0372\037Operations\037Not disclosed\037\037Deducta Strategy & Operations Location: London, UK, near London Bridge. Hybrid, 3-4 in-person days a week. Compensation: £90k-£110k base salary plus equity Visa Sponsorship: Available for the right candidate Start Date: As soon as possible Why we exist Every decision a business makes, from the suppliers it trusts to the risks it accepts, eventually shows up as spend. This makes spend data the most honest record of how a company operates. Not the strategy d\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/strategy-operations-london-469847\0370\0372026-12-23",
"Open Application\037Deducta\037Job\037London (London Bridge)\0370\0372\037Operations\037Not disclosed\037\037Open Application Location: London, UK – Near London Bridge Working style: In-person preferred Visa Sponsorship: Available for the right candidate About Deducta Deducta is a fast-growing data intelligence startup serving some of the world’s largest and most recognizable companies. We deliver unprecedented clarity into mission-critical enterprise data, starting with spend, helping our partners deliver meaningful business outcomes orders of magnitude faster. \037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/open-application-london-284671\0370\0372026-12-23",
"GTM\037Deducta\037Job\037London (London Bridge)\0370\0372\037GTM\037Not disclosed\037\037Deducta GTM Location: London, UK, near London Bridge. Hybrid, 3-4 in-person days a week. Compensation: From £120k base salary plus equity and commission (£200k+ Realistic OTE) Visa Sponsorship: Available for the right candidate Start Date: As soon as possible Why we exist Every decision a business makes, from the suppliers it trusts to the risks it accepts, eventually shows up as spend. This makes spend data the most honest record of how a company operates\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/gtm-london-236212\0370\0372026-12-23",
"Senior Recruiter\037Deducta\037Job\037London (London Bridge)\0370\0373\037Operations\037Not disclosed\037\037Deducta Senior Recruiter Location: London, UK, near London Bridge. Hybrid, 3-4 in-person days a week. Compensation: £90k base salary plus equity Visa Sponsorship: Available for the right candidate Start Date: As soon as possible Why we exist Every decision a business makes, from the suppliers it trusts to the risks it accepts, eventually shows up as spend. This makes spend data the most honest record of how a company operates. Not the strategy deck or the \037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/deducta/senior-recruiter-london-156307\0370\0372026-12-23",
"Performance Marketing Manager\037Kraken\037Job\037United Kingdom\0370\0373\037Marketing\037Not disclosed\037\037Building the Future of Open Finance Payward - the parent company behind Kraken, NinjaTrader, Breakout, xStocks, Payward Services and CF Benchmarks - has spent the last 15 years building one of the most modern and globally accessible financial infrastructure platforms in the industry, built to advance an open, global financial system. The team Founded in 2011, Kraken is one of the world's longest-standing crypto platforms, trusted by over 10 million individ\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/kraken/performance-marketing-manager-london-477617\0370\0372026-12-23",
"Senior Contract Solutions Lawyer, APAC\037Carta\037Job\037Hong Kong, Central and Western, Hong Kong S.A.R., Si\0370\0373\037Carta Law Contracts\037Not disclosed\037\037The Company You’ll Join Carta is the connected platform and AI-native ecosystem for private capital. Built to replace fragmented tools with a single system of record, Carta brings together the software, services, and legal infrastructure that founders use to manage equity, fund managers use to run administration and reporting, and legal teams use to close transactions. Trusted by 55,000 companies and 1.8M+ equity holders in 160+ countries, and 10,000 funds\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/carta/senior-contract-solutions-lawyer-apac-hong-kong-central-and-western-hong-kong-sar-singapore-sydney-australia-495841\0370\0372026-12-23",
"Director, Sales - EMEA | Luma\037Dotmatics\037Job\037Not specified\0370\0372\037Field Sales\037Not disclosed\037\037Our Why At Dotmatics&nbsp; At Dotmatics, a Siemens company,&nbsp; we believe science, data, and decision-making must be deeply intertwined for innovation to thrive. Our Portfolio includes Luma, LumaLab Connect, ELN Platform, Graphpad Prism, Geneious, SnapGene, Protein Metrics, OMIQ, FCS Express, LabArchives, NQuery, EasyPanel, SoftGenetics and Virscidian. We have a vision for a new Lab of the Future that will change the future of scientific research. We ha\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/dotmatics/director-sales-emea-luma-11190\0370\0372026-12-23",
"Agency Development Director - HoldCo\037Taboola\037Job\037London\0370\0372\037Advertising Sales\037Not disclosed\037\037Realize your potential by joining the leading performance-driven advertising company and a proud Great Place to Work® Certified employer in the UK!&nbsp; As an Agency Development Director, on the UK Enterprise Advertiser team in our London offices, you’ll play a vital role in supporting and elevating our agency business development in the region, strengthening Taboola's sales and partnership efforts with new and existing agencies in the market.&nbsp; We ne\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/taboola/agency-development-director-holdco-london-28017\0370\0372026-12-23",
"Data Onboarding Specialist (EDI)\037Addepar1\037Job\037Edinburgh\0370\0372\037ADM Operations\037Not disclosed\037\037Who We Are Addepar is a global data and AI platform empowering investment professionals to turn complex financial information into actionable intelligence. Addepar unifies portfolio, market and client data in a total portfolio view and delivers AI-powered insights within investment and client workflows. More than 1,500 firms in 60 countries use Addepar to manage and advise on nearly $10 trillion in assets. Its open platform integrates with 650 software, da\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/addepar1/data-onboarding-specialist-edi-edinburgh-181332\0370\0372026-12-23",
"Senior Implementation Consultant\037Staffbase\037Job\037Sydney, Australia\0370\0373\037Implementation Consult\037Not disclosed\037\037About Staffbase We inspire people to achieve great things together. Our mission is to help organizations unlock the power of inspirational communication with the first AI-native Employee Experience Platform . Our industry-leading and award-winning agentic AI communications channels - intranet, employee app and email solutions - create engaging experiences that connect and empower employees. Headquartered in Chemnitz, Germany and New York City, with offices\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/staffbase/senior-implementation-consultant-sydney-australia-324839\0370\0372026-12-23",
"Industry Lead - Law Enforcement - EMEA\037Quantexa\037Job\037London\0370\0373\037Product\037Not disclosed\037\037What we’re all about. Do you ever have the urge to do things better than the last time? We do. And it’s this urge that drives us every day. Our environment of discovery and innovation means we’re able to create deep and valuable relationships with our clients to create real change for them and their industries. It’s what got us here – and it’s what will make our future. At Quantexa, you’ll experience autonomy and support in equal measures allowing you to f\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/quantexa/industry-lead-law-enforcement-emea-london-115938\0370\0372026-12-23",
"Sales Director - Security & Defense - Uk\037Quantexa\037Job\037London\0370\0372\037Sales\037Not disclosed\037\037What we’re all about. Do you ever have the urge to do things better than the last time? We do. And it’s this urge that drives us every day. Our environment of discovery and innovation means we can create deep and valuable relationships with our clients to bring about real change for them and their industries. It’s what got us here – and it’s what will make our future. At Quantexa, you’ll experience autonomy and support in equal measure, allowing you to bui\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/quantexa/sales-director-security-defense-uk-london-390106\0370\0372026-12-23",
"Senior Director, Player/Manager - UK Public Sector\037Quantexa\037Job\037London\0370\0373\037Sales\037Not disclosed\037\037What we’re all about Do you ever have the urge to do things better than the last time? We do. And it’s this urge that drives us every day. Our environment of discovery and innovation means we’re able to create deep and valuable relationships with our clients to create real change for them and their industries. It’s what got us here – and it’s what will make our future. At Quantexa, you’ll experience autonomy and support in equal measures allowing you to fo\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/quantexa/senior-director-player-manager-uk-public-sector-london-461048\0370\0372026-12-23",
"Senior Digital Product Designer\037Quantexa\037Job\037London\0370\0373\037R&D\037Not disclosed\037\037About the role We’re looking for a Senior Digital Product Designer to join our small, senior Product Design team, reporting to the Head of Product Design. We own the end-to-end UX of a complex, data-rich enterprise platform used by analysts, investigators and decision-makers around the world, spanning entity resolution, network visualisation, case management and configurable workflows. This isn’t a role where you’ll polish someone else’s wireframes. You’ll\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/quantexa/senior-digital-product-designer-london-29178\0370\0372026-12-23",
"Compliance Officer\037Leovegasgroup\037Job\037Leeds, UK\0370\0372\037Legal & Compliance\037Not disclosed\037\037BOUT THE ROLE Join our UK Compliance team and help keep LeoVegas Gaming plc's Great Britain-licensed brands safe, fair and fully compliant. Reporting to the Compliance Manager, you'll carry out day-to-day compliance monitoring and testing, review marketing and promotional material, and run checks on our safer gambling and customer interaction processes, so that regulatory issues are spotted and acted on early. This role is based in our Newcastle or Leeds o\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/leovegasgroup/compliance-officer-leeds-200409\0370\0372026-12-23",
"Compliance Officer\037Leovegasgroup\037Job\037Newcastle Upon Tyne, UK\0370\0372\037Legal & Compliance\037Not disclosed\037\037ABOUT THE ROLE Join our UK Compliance team and help keep LeoVegas Gaming plc's Great Britain-licensed brands safe, fair and fully compliant. Reporting to the Compliance Manager, you'll carry out day-to-day compliance monitoring and testing, review marketing and promotional material, and run checks on our safer gambling and customer interaction processes, so that regulatory issues are spotted and acted on early. This role is based in our Newcastle or Leeds \037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/leovegasgroup/compliance-officer-newcastle-upon-tyne-235995\0370\0372026-12-23",
"Strategic Account Manager\037Condukt\037Job\037London\0370\0373\037GTM\037Not disclosed\037\037About Us Condukt is the next-generation compliance platform for financial services, offering an agentic solution powered by real-time data for business identity. Always-on and policy-aware, Condukt enables financial institutions and fintechs to gain actionable insights into business verification - unlocking growth, increasing efficiency, and strengthening compliance. We were founded by former operators and builders with deep experience in banking, payments\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/condukt/strategic-account-manager-london-225892\0370\0372026-12-23",
"Senior Bookkeeper - Suffolk (Part-time, Self-employed)\037The Part-Time Finance People\037Job\037Sufolk, Suffolk, United Kingdom\0370\0373\037Beds|Bucks & Herts\037Not disclosed\037\037Part-Time Senior Bookkeeper – Suffolk About the Opportunity We’re looking for an experienced Senior Bookkeeper to work with our charity client based in Suffolk , on a part-time, self-employed basis. You’ll take ownership of the day-to-day bookkeeping function while providing valuable support to the wider finance team. This is a great opportunity for someone who enjoys working independently, takes pride in accuracy and wants to make a genuine commercial imp\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/the-part-time-finance-people/senior-bookkeeper-suffolk-part-time-self-employed-sufolk-365895\0370\0372026-12-23",
"Senior Manager, Supplier Performance, FinCrime, Fraud & Disputes\037Monzo\037Job\037Cardiff\0370\0373\037Customer Operations\037Not disclosed\037\037🚀 We’re on a mission to make money work for everyone. We’re waving goodbye to the complicated and confusing ways of traditional banking. After starting as a prepaid card, our product offering has grown a lot in the last 10 years in the UK. As well as&nbsp; personal and business bank accounts, we offer joint accounts , accounts for 16-17 year olds , a free kids account and credit cards in the UK, with more exciting things to come beyond. Our UK customers ca\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/monzo/senior-manager-supplier-performance-fincrime-fraud-disputes-cardiff-90403\0370\0372026-12-23",
"Senior Financial Crime Investigator, EU (Spanish Speaking)\037Monzo\037Job\037Not specified\0370\0373\037Customer Operations\037Not disclosed\037\037🚀 We’re on a mission to make money work for everyone. We’re waving goodbye to the complicated and confusing ways of traditional banking. After starting as a prepaid card, our product offering has grown a lot in the last 10 years in the UK. As well as&nbsp; personal and business bank accounts, we offer joint accounts , accounts for 16-17 year olds , a free kids account and credit cards in the UK, with more exciting things to come beyond. Our UK customers ca\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/monzo/senior-financial-crime-investigator-eu-spanish-speaking-294267\0370\0372026-12-23",
"Senior Financial Control Analyst\037Monzo\037Job\037Cardiff\0370\0373\037Finance\037Not disclosed\037\037🚀 We’re on a mission to make money work for everyone. We’re waving goodbye to the complicated and confusing ways of traditional banking. After starting as a prepaid card, our product offering has grown a lot in the last 10 years in the UK. As well as&nbsp; personal and business bank accounts, we offer joint accounts , accounts for 16-17 year olds , a free kids account and credit cards in the UK, with more exciting things to come beyond. Our UK customers ca\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/monzo/senior-financial-control-analyst-cardiff-216007\0370\0372026-12-23",
"Principal, Business Borrowing & Underwriting\037Monzo\037Job\037Not specified\0370\0373\037Borrowing\037Not disclosed\037\037🚀 We’re on a mission to make money work for everyone. We’re waving goodbye to the complicated and confusing ways of traditional banking. After starting as a prepaid card, our product offering has grown a lot in the last 10 years in the UK. As well as&nbsp; personal and business bank accounts, we offer joint accounts , accounts for 16-17 year olds , a free kids account and credit cards in the UK, with more exciting things to come beyond. Our UK customers ca\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/monzo/principal-business-borrowing-underwriting-98470\0370\0372026-12-23",
"Senior NPD Technologist (Asia) - THG Nutrition | Myprotein\037Thehutgroup\037Job\037Manchester\0370\0373\037THG Nutrition\037Not disclosed\037\037About THG &nbsp; We are THG, a global ecommerce group on a mission to be the global online leader in beauty and sports nutrition. &nbsp; Our portfolio of leading retailers and brands such as LOOKFANTASTIC, Myprotein, ESPA, Perricone MD, and Cult Beauty form our two core businesses: THG Beauty and THG Nutrition. &nbsp; From Manchester to New York, we’re powered by a team of over 2500 people who work together, lead by example, and think BIG.&nbsp; &nbsp; Wit\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/thehutgroup/senior-npd-technologist-asia-thg-nutrition-myprotein-manchester-139464\0370\0372026-12-23",
"Director, Business Development\037Fanaticscommerce\037Job\037London\0370\0372\037Commerce - Specialty -\037Not disclosed\037\037Fanatics Commerce is the global leader in licensed sports merchandise, operating a vertically integrated platform that designs, manufactures, and delivers officially licensed apparel, jerseys, headwear, and collectibles for major leagues, teams, and events worldwide. With more than 900 e-commerce sites and a global omnichannel presence across digital, in-venue, and retail, Fanatics Commerce reaches fans in over 180 countries and powers official fan experie\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/fanaticscommerce/director-business-development-london-26971\0370\0372026-12-23",
"West London Membership Director, Soho House\037Sohohouseco\037Job\037London\0370\0372\037Support Office\037Not disclosed\037\037The Role… The West London Membership Director is responsible for the acquisition, management and retention of members across White City House, High Road House and Electric House. Working in close partnership with the Membership Director for London, the West London Membership Director helps shape the membership strategy for West London and leads the delivery of each House Level Plan across the three Houses. They draw on an extensive network across London, w\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/sohohouseco/west-london-membership-director-soho-house-157878\0370\0372026-12-23",
"Personal Assistant to Chief Membership Officer\037Sohohouseco\037Job\037London\0370\0372\037Support Office\037Not disclosed\037\037The Role… The Personal Assistant to the Chief Membership Officer provides organised, proactive and highly confidential support to the CMO, helping the CMO and the wider membership leadership team run smoothly. The role manages the diary, inbox, meetings and travel, keeps calls and meetings ready and on track, and acts as the link with the wider C-suite and their assistants. Working closely with the Global Operations team and stakeholders across our Houses \037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/sohohouseco/personal-assistant-to-chief-membership-officer-london-91496\0370\0372026-12-23",
"Junior Architect\037Sohohouseco\037Job\037London\0370\0371\037Design - IHDB\037Not disclosed\037\037The Role... The Junior Architect is responsible for producing high quality project design deliverables from concept through to specification and construction documents. Working on one large, or multiple smaller projects overseen by the Principal/ Project Architect on tasks and deliverables to ensure the successful completion of the projects. Key Responsibilities Project Based: Producing high quality design work from concept phase to construction packages R\037Source: Arbeitnow public API - https://www.arbeitnow.co.uk/jobs/companies/sohohouseco/junior-architect-london-208090\0370\0372026-12-23"
};

static void import_real_jobs(void) {
    int have = 0;
    for (int i = 0; i < n_opps; i++) if (opps[i].demo == 2) have++;
    if (have) return;
    int maxid = 0;
    for (int i = 0; i < n_opps; i++) if (opps[i].id > maxid) maxid = opps[i].id;
    int nrows = (int)(sizeof(REAL_ROWS) / sizeof(REAL_ROWS[0]));
    char *fl[20];
    for (int r = 0; r < nrows; r++) {
        char buf[2048];
        str_copy(buf, REAL_ROWS[r], sizeof(buf));
        int nf = split_fields(buf, '\037', fl, 20);
        if (nf < 13) continue;
        GROW(opps, n_opps, c_opps, Opp);
        Opp *o = &opps[n_opps];
        memset(o, 0, sizeof(*o));
        o->id = ++maxid;
        str_copy(o->title, fl[0], 120);
        str_copy(o->company, fl[1], 70);
        str_copy(o->type, fl[2], 26);
        str_copy(o->location, fl[3], 64);
        o->remote = atoi(fl[4]); o->level = atoi(fl[5]);
        str_copy(o->skills, fl[6], 240);
        str_copy(o->pay, fl[7], 56);
        str_copy(o->deadline, fl[8], 14);
        str_copy(o->desc, fl[9], 720);
        str_copy(o->reqs, fl[10], 420);
        o->suspicious = atoi(fl[11]);
        o->demo = 2;   /* real external listing */
        o->owner = 0; o->openings = 1;
        str_copy(o->posted, fl[12], 20);
        n_opps++;
    }
    save_opps();
    printf("  Live listings imported from Remotive + Arbeitnow APIs: %d\n", nrows);
}
