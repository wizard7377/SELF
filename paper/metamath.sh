#!/bin/sh
# Builds SELF's Metamath database and its HTML, and writes paper/index.html.
#
#   ./metamath.sh        regenerate, verify, and write the pages
#   ./metamath.sh --zf   first re-export the ZF lemmas from src/zf
#
# Stops at the first step that fails, and fails if any proof does not verify.
set -eu
paper=$(cd "$(dirname "$0")" && pwd)

if [ "${1-}" = --zf ]; then
    echo "== ZF lemmas"
    (cd "$paper/../src" && swipl -Dassert_proofs=true -Dcheck_proofs=false \
        -g "consult('../paper/src/metamath/zf_export.pl'), zf_export('../paper/src/metamath')" \
        -t halt zf.pl)
fi

echo "== rules, trees and claims from the paper"
cd "$paper/src/prolog"
python3 extract.py >/dev/null
python3 claims.py >/dev/null

echo "== self.mm"
cd "$paper/src/metamath"
swipl -g mm_main -t halt export.pro

echo "== verify"
# metamath reports success even after a failed proof, so count its errors.
errors=$(metamath "read self.mm" "verify proof *" exit | grep -c '^?Error' || true)
if [ "$errors" -ne 0 ]; then
    echo "metamath: $errors error(s); run it by hand to see them" >&2
    exit 1
fi
echo "every proof verifies"

echo "== html"
swipl -g mm_html -t halt export.pro
echo "open $paper/index.html"
