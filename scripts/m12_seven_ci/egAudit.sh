set -euo pipefail
lake env lean AuditV12Remaining.lean 2>&1 | tee /tmp/eg-axioms.log
if grep -nF -e 'sorryAx' -e 'Lean.ofReduceBool' -e 'error:' /tmp/eg-build.log /tmp/eg-axioms.log; then
  echo '::error::Build error or nonstandard axiom in EulerianGrothendieck.'
  exit 1
fi
grep -F "UniformLanczos.Profile.lemma_5_7a' depends on axioms:" /tmp/eg-axioms.log
grep -F "UniformLanczos.Joined.endpoint_actual' depends on axioms:" /tmp/eg-axioms.log
grep -F "coeff_eq_G' depends on axioms:" /tmp/eg-axioms.log

