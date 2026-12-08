set -euo pipefail
test "$(git rev-parse HEAD)" = "$M12_HEAD"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.35.0-rc3'
curl --proto '=https' --tlsv1.2 -fsSL --retry 6 --retry-all-errors --retry-delay 5 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '0272bbe1c093d038d7257ab15306abd58245f9ff'
lake exe cache get
git rev-parse HEAD | tee /tmp/m12-krein-exponential.log
mkdir -p /tmp/m12-krein-exponential-olean/Manuscript16 /tmp/m12-krein-exponential-olean/EulerianGrothendieck
lake env bash -c 'export LEAN_PATH="/tmp/m12-krein-exponential-olean:$LEAN_PATH"; lean -M16768 -o /tmp/m12-krein-exponential-olean/Manuscript16/V166L2SpectralInverse.olean Manuscript16/V166L2SpectralInverse.lean' 2>&1 | tee -a /tmp/m12-krein-exponential.log
lake env bash -c 'export LEAN_PATH="/tmp/m12-krein-exponential-olean:$LEAN_PATH"; lean -M16768 -o /tmp/m12-krein-exponential-olean/EulerianGrothendieck/KreinBilateralJacobi20261127.olean EulerianGrothendieck/KreinBilateralJacobi20261127.lean' 2>&1 | tee -a /tmp/m12-krein-exponential.log
lake env bash -c 'export LEAN_PATH="/tmp/m12-krein-exponential-olean:$LEAN_PATH"; lean -M16768 -o /tmp/m12-krein-exponential-olean/EulerianGrothendieck/KreinEditorialAlgebra.olean EulerianGrothendieck/KreinEditorialAlgebra.lean' 2>&1 | tee -a /tmp/m12-krein-exponential.log
lake env bash -c 'export LEAN_PATH="/tmp/m12-krein-exponential-olean:$LEAN_PATH"; lean -M16768 EulerianGrothendieck/KreinExponential20261127.lean' 2>&1 | tee -a /tmp/m12-krein-exponential.log
if grep -Eq 'sorryAx|Lean.ofReduceBool|error:|declaration uses .sorry.' /tmp/m12-krein-exponential.log; then exit 1; fi
python - <<'PY'
from pathlib import Path
import re
t=Path('/tmp/m12-krein-exponential.log').read_text()
names=["E_zero","E_add","E_inverse","E_selfAdjoint","parity_E","symmetry_zero","symmetry_involution","symmetry_krein_selfAdjoint","symmetry_conjugation","metric_eq","metric_inverse","E_injective","metric_pair","metric_strict_positive","symmetry_product","transvection_square","transvection_composition","exponential_parity_conjugate","exponential_spectrum_even","exponential_diagonal_even","metric_diagonal_positive_time"]
count=0
for name in names:
    full="'M12KreinExponential."+name+"'"
    found=re.findall(re.escape(full)+r" depends on axioms: \[([^\]]*)\]",t,re.S)
    assert found or full+" does not depend on any axioms" in t,full
    for a in found:
        assert {x.strip() for x in a.split(',') if x.strip()} <= {'propext','Quot.sound','Classical.choice'},(full,a)
    count+=1
assert count==21
print("SUCCESS M12 KREIN EXPONENTIAL AUDIT",count)
PY
