set -euo pipefail
test "$(git rev-parse HEAD)" = "$M12_HEAD"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.35.0-rc3'
curl --proto '=https' --tlsv1.2 -fsSL --retry 6 --retry-all-errors https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = '0272bbe1c093d038d7257ab15306abd58245f9ff'
lake exe cache get
mkdir -p /tmp/JacobiDKActualGram20261127/Manuscript16 /tmp/JacobiDKActualGram20261127/EulerianGrothendieck
git rev-parse HEAD | tee /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/Manuscript16/V166L2SpectralInverse.olean Manuscript16/V166L2SpectralInverse.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/KreinBilateralJacobi20261127.olean EulerianGrothendieck/KreinBilateralJacobi20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiFrechet20261127.olean EulerianGrothendieck/JacobiFrechet20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiDuhamel20261127.olean EulerianGrothendieck/JacobiDuhamel20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiExpFrechet20261127.olean EulerianGrothendieck/JacobiExpFrechet20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiFourier20261127.olean EulerianGrothendieck/JacobiFourier20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiPropagation20261127.olean EulerianGrothendieck/JacobiPropagation20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiDKBilateral20261127.olean EulerianGrothendieck/JacobiDKBilateral20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiStrongCompressions20261127.olean EulerianGrothendieck/JacobiStrongCompressions20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiSmoothCompressions20261127.olean EulerianGrothendieck/JacobiSmoothCompressions20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiCFCIntegral20261127.olean EulerianGrothendieck/JacobiCFCIntegral20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiSchwartzFourier20261127.olean EulerianGrothendieck/JacobiSchwartzFourier20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiDKFourierBridge20261127.olean EulerianGrothendieck/JacobiDKFourierBridge20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiFiniteSpectrum20261127.olean EulerianGrothendieck/JacobiFiniteSpectrum20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiFourierLocality20261127.olean EulerianGrothendieck/JacobiFourierLocality20261127.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiSchwartzFrechetTransport20261129.olean EulerianGrothendieck/JacobiSchwartzFrechetTransport20261129.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiArbitraryBilateralFrechet20261130.olean EulerianGrothendieck/JacobiArbitraryBilateralFrechet20261130.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 -o /tmp/JacobiDKActualGram20261127/EulerianGrothendieck/JacobiSummedSchwartzLocality20261130.olean EulerianGrothendieck/JacobiSummedSchwartzLocality20261130.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
lake env bash -c 'export LEAN_PATH="/tmp/JacobiDKActualGram20261127:$LEAN_PATH"; lean -M16768 EulerianGrothendieck/JacobiFrechetSummedIdentification20261130.lean' 2>&1 | tee -a /tmp/JacobiDKActualGram20261127.log
python - <<'PY'
from pathlib import Path
import re
source=Path('EulerianGrothendieck/JacobiFrechetSummedIdentification20261130.lean').read_text()
log=Path('/tmp/JacobiDKActualGram20261127.log').read_text()
assert not re.search(r'\b(sorry|admit|axiom|opaque|native_decide)\b',source)
assert 'sorryAx' not in log and 'Lean.ofReduceBool' not in log and not re.search(r'\.lean:\d+:\d+: error',log)
names=re.findall(r'^#print axioms (\S+)$',source,re.M)
assert len(names)==10
for name in names:
    m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
    if m:
        assert {x.strip() for x in m.group(1).split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'},name
    else:
        assert "'"+name+"' does not depend on any axioms" in log,name
    print('AXIOM AUDIT SUCCESS',name)
print('SUCCESS',len(names))
PY
