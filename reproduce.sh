#!/usr/bin/env bash
# Reproduce the checked export from the exact MIT input, independently of the Lean source build.
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
mkdir -p replay
cd replay
if [[ ! -f compact-solution.ndjson.zst ]]; then
  curl --fail --location --retry 3 -o input.part https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst
  mv input.part compact-solution.ndjson.zst
fi
zstd -dc compact-solution.ndjson.zst > full.ndjson
echo 'ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b  full.ndjson' | sha256sum -c -
g++ -O3 -std=c++20 ../tools/idx.cpp -o indexer
g++ -O3 -std=c++20 ../tools/slice.cpp -o slicer
./indexer < full.ndjson
python3 -B ../tools/specialize.py
python3 -B ../tools/trace.py > beta.trace
cmp beta.trace ../verification/beta.trace
(cd "$base" && lean --run tools/Beta.lean)
./slicer > RH.ndjson
echo 'cf637d39b8c992bb278bd1ba803c74dacaa967daae133f53509ca87c25842577  RH.ndjson' | sha256sum -c -
cmp -n 351098073 full.ndjson RH.ndjson
checker="${CHECKER:-$(lean --print-prefix)/bin/con-ron}"
"$checker" --verified --jobs="${JOBS:-7}" --progress=20000 RH.ndjson
