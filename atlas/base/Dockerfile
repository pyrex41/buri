FROM debian:trixie-slim
RUN apt-get update && apt-get install -y --no-install-recommends erlang-base python3 util-linux && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY out/*.beam out/reducer out/baseline out/
COPY raft/ raft/
CMD ["./raft/kv","up"]
