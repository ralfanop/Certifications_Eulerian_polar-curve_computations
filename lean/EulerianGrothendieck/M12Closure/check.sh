#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD/M12Closure:$LEAN_PATH"
for n in M12Winding M12Transfer M12Joint M12Interchange M12Resolvent M12Recurrence M12Perturb M12Final M12Combined; do
  lean -o "M12Closure/$n.olean" "M12Closure/$n.lean"
done
cat > M12Closure/Audit.lean <<'LEAN'
import M12Combined
#print axioms UniformLanczos.M12RevisedTransfer.recurrence
#print axioms UniformLanczos.M12Closure.finiteCutoff
#print axioms UniformLanczos.M12Closure.kreinMetric521
#print axioms UniformLanczos.M12Closure.metric_from_revised
LEAN
lean M12Closure/Audit.lean | tee M12Closure/audit.log
python3 - <<'PY'
import re,pathlib
s=pathlib.Path('M12Closure/audit.log').read_text()
for name in ['M12RevisedTransfer.recurrence','M12Closure.finiteCutoff','M12Closure.kreinMetric521','M12Closure.metric_from_revised']:
    m=re.search(re.escape("'UniformLanczos."+name+"' depends on axioms: ")+r"\[([^\]]*)\]",s)
    assert m and set(re.split(r",\s*",m[1])) <= {"propext","Classical.choice","Quot.sound"},name
PY
