# Written by ChatGPT.
#!/usr/bin/env bash

set -e

lake exe cache get

lake build PromiseOR

lake env leanexport PromiseOR.LowerBoundProofs.theorem_promiseOr \
    -- main_promise_or_lower_bound > PromiseOR.ndjson

sha256sum --check PromiseOR.sha256

lake env leanchecker --from-export PromiseOR.ndjson

echo "Proof successfully reproduced and verified."bash verify.sh
