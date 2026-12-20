#!/bin/sh
set -eu
cd "$(dirname "$0")"
REPO=${REPO:-../../../buri-g0-ledger}
IMAGE=${IMAGE:-$(cat ../../../buri/_build/sail19/model-image)}
ARM819_ENV=${ARM819_ENV:-/nix/store/rf3b7wqjlbd2jv7wiqf19v863ab34fgc-islaris-sail-env}
python3 -B spike-index.py b --root "$REPO" > objects.jsonl
python3 -B "$REPO/scripts/arm_queries.py" b queries objects.jsonl --env "$ARM819_ENV" --image "$IMAGE" "$@"
python3 -B spike-index.py b --root "$REPO" --queries queries > spike-819.jsonl
