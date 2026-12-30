# AKSHASVIRS

**Beyond a Lifetime. Beyond a Name.**

AKSHASVIRS is a professional networking and opportunity platform written as a single-file C web application. One binary serves both the web interface and the JSON API, and stores data in flat files. It needs no framework or database.

> This is an academic prototype. It is not hardened for real users or real personal data. See [Limitations](#limitations-and-security-notes).

## Features

- **Accounts and profiles** for students, freshers, professionals, mentors, recruiters and founders
- **Opportunities**: browse, search, save, apply and track applications
- **Explainable matching** that shows match reasons and skill gaps
- **Recruiter tools** to rank and compare candidates and update their status
- **Projects and collaboration** with project applications
- **Networking**: connections, messages, communities, posts and notifications
- **Safety controls**: report and block
- **Career assistant**, rule-based by default, with an optional remote AI model

## Quick start

On Linux or WSL with GCC installed:

```bash
git clone https://github.com/naisha01-sun/AKSHASVIRS-.git
cd AKSHASVIRS-
gcc -O2 -Wall -o akshasvirs AKSHASVIRS_render.c
./akshasvirs
```

Open <http://localhost:8080>.

Demo accounts use the password `aksha2026`:

| Role | Email |
|---|---|
| Student | `aarav@student.aksha.dev` |
| Recruiter | `meera@northlight.aksha.dev` |
| Mentor | `rao@mentor.aksha.dev` |
| Founder | `kabir@founder.aksha.dev` |

For Docker, configuration, deployment and troubleshooting, see [SETUP.md](SETUP.md).

## How it works

| Layer | Implementation |
|---|---|
| Server | POSIX sockets, HTTP/1.1, single process handling one request at a time |
| API | Hand-written router under `/api/` |
| Front end | Single-page app embedded in the C source |
| Storage | Flat `.dat` files, by default in `aks_data/` |
| Authentication | Salted, iterated SHA-256 and `HttpOnly` session cookies |

## Demo and imported data

On first run the app creates fictional people, listings, projects and posts. It also imports a snapshot of job listings (150 rows) from the Remotive and Arbeitnow APIs that is compiled into the source. The snapshot is **not refreshed live**, so listings may be closed or out of date.

## Project structure

```
AKSHASVIRS_render.c   Server, API, front end, seed data and self-tests
Dockerfile            Two-stage Debian build
```

## Testing

```bash
./akshasvirs --test
```

This runs the built-in self-tests using a separate `aks_data_test/` directory.

## Limitations and security notes

- No HTTPS, and session cookies are not marked `Secure`. Put it behind a TLS proxy if you host it.
- The server listens on **all network interfaces**, not only localhost.
- Demo accounts with a public password are created on first run.
- Password hashing is self-implemented. Use a vetted algorithm such as Argon2id before storing real passwords.
- There is no email delivery or password reset.
- Requests are handled one at a time, so a slow request delays everyone else.
