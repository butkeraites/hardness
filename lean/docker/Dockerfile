# Imagem base oficial do Debian, fixada por digest (índice multi-arquitetura; roda linux/arm64).
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git zstd \
 && rm -rf /var/lib/apt/lists/*
RUN useradd --uid 10001 --create-home lean \
 && mkdir -p /home/lean/.elan /home/lean/.cache /projeto/.lake \
 && chown -R lean:lean /home/lean /projeto
ENV PATH=/home/lean/.elan/bin:/usr/local/bin:/usr/bin:/bin
USER lean
WORKDIR /projeto
