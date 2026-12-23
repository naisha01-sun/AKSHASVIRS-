FROM debian:bookworm-slim AS build
RUN apt-get update && apt-get install -y --no-install-recommends gcc libc6-dev make && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY AKSHASVIRS_render.c /app/AKSHASVIRS.c
RUN gcc -O2 -Wall -Wextra -o /app/akshasvirs /app/AKSHASVIRS.c

FROM debian:bookworm-slim
WORKDIR /app
COPY --from=build /app/akshasvirs /app/akshasvirs
ENV PORT=8080
EXPOSE 8080
CMD ["/app/akshasvirs"]
