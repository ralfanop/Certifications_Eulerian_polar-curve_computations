set -euo pipefail
LEAN_BIN="$(lake env which lean)"
export LEAN_PATH="$PWD/lean:$(lake env printenv LEAN_PATH)"
for module in V035ExactCoefficients V035JacobiCorollary; do
  "$LEAN_BIN" -M 4096 -o "lean/$module.olean" "lean/$module.lean" 2>&1 | tee "results/$module.log"
done
"$LEAN_BIN" lean/AuditV035.lean 2>&1 | tee results/AuditV035.log
if grep -nF -e 'sorryAx' -e 'Lean.ofReduceBool' -e 'error:' results/V035*.log results/AuditV035.log; then
  echo '::error::Build error or nonstandard axiom in V035.'
  exit 1
fi
grep -F "exact_beta_two' depends on axioms:" results/AuditV035.log
grep -F "jacobi_normalisation_lanczos' depends on axioms:" results/AuditV035.log

