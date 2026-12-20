#!/bin/sh
set -eu
cd "$(dirname "$0")"
REPO=${REPO:-../../../buri-g0-ledger}
W=${W:-../../../buri/_build/sail19/check/out/tmp.kRiUveEddT/b}
IMAGE=${IMAGE:-$(cat ../../../buri/_build/sail19/model-image)}
ARM819_ENV=${ARM819_ENV:-/nix/store/rf3b7wqjlbd2jv7wiqf19v863ab34fgc-islaris-sail-env}
mkdir -p b/buri b/instructions
for name in BuriArmAdds BuriArmDecode BuriArmSeq BuriArmFastPath; do
 cp "$W/buri/$name.vo" b/buri/
done
for name in BuriJitWords BuriJitModels BuriJitMem Probe; do
 test ! -e "b/$name.status" || { echo "Use a fresh directory for a new build" >&2; exit 1; }
 cp "$REPO/spikes/jit-in-model-aarch64/coq/$name.v" b/buri/
done
docker run --rm --network none --platform linux/amd64 --memory=12g --cpus=3 --read-only --tmpfs /tmp:size=256m -v "$PWD/b:/b" -e ARM819_ENV="$ARM819_ENV" "$IMAGE" bash -ec '
cd /b
export COQPATH="$ARM819_ENV/lib/coq/8.19/user-contrib" PATH="$ARM819_ENV/bin:$PATH"
coqc --version
ulimit -v 7340032
compile() {
 echo "Start $1"
 local rc=0
 timeout 480 coqc -Q "$COQPATH/SailStdpp" SailStdpp -R "$COQPATH/SailArm" SailArm -Q /b/buri BuriArm "buri/$1.v" >"$1.log" 2>&1 || rc=$?
 echo "$rc" >"$1.status"
 echo "End $1 $rc"
 return "$rc"
}
(compile BuriJitWords && compile BuriJitModels) &
pid=$!
rc=0
compile BuriJitMem || rc=1
compile Probe || rc=1
wait "$pid" || rc=1
exit "$rc"
'
