"""Compile the exponential Taylor transfer and inspect every new declaration."""
import os
import audit
assert audit.output(['git','rev-parse','HEAD'])==os.environ['M12_HEAD']
audit.shell('stage',audit.EG)
audit.pinned()
audit.check_modules(['M12CutoffExponentialTaylorTransfer'],'m12-exponential-taylor-transfer')
