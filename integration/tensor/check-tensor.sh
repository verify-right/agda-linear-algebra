#!/usr/bin/env bash
# Paths are source roots, independent of the user's Agda library registry.
set -euo pipefail
cd "$(dirname "$0")/../.."
: "${AGDA:=agda}" "${STDLIB_SRC:?set STDLIB_SRC}" "${PROB_SRC:?set PROB_SRC}"
: "${POLY_SRC:?set POLY_SRC}" "${ATG_SRC:?set ATG_SRC}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(
  flock -x 8
  while pgrep -x agda >/dev/null; do sleep 2; done
  "$AGDA" --version | grep -F 'Agda version 2.10.0'
  "$AGDA" --safe --without-K -WnoUnsupportedIndexedMatch --no-libraries \
    -i src -i integration/tensor -i "$STDLIB_SRC" -i "$PROB_SRC" -i "$POLY_SRC" -i "$ATG_SRC" \
    --compile --ghc-dont-call-ghc --no-main --compile-dir="$out" \
    integration/tensor/TensorRegression.agda +RTS -M8G -RTS
) 8>/tmp/agda-research.lock
cd "$out"
symbol() {
  grep -m1 -oE "^d_${1}_[0-9]+ ::" MAlonzo/Code/TensorRegression.hs | cut -d' ' -f1
}
cat > TensorTest.hs <<END
import MAlonzo.Code.TensorRegression
main = do
  let tests = ($(symbol allEntries), $(symbol powerEntry), $(symbol mass))
  print tests
  if tests == (True,1,8) then pure () else fail "tensor regression"
END
ghc -v0 -O0 -j2 TensorTest.hs -o tensor-test
./tensor-test
