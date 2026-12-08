set -euo pipefail
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.24.0'
# Stage the tracked, unmodified root-project operator modules in the pinned subproject.
mkdir -p EulerianGrothendieck
for module in KreinEditorialAlgebra KreinExponential20261127 JacobiGeneralContourComposition20261201 JacobiGeneralContourJets20261201 JacobiHigherJetSpatialRemoval20261201 JacobiResolventWeights20261127 JacobiNormalizedCauchy20261130 JacobiAnalyticResolvent20261130 JacobiLocalJetCutoff20261130 JacobiStrongCompressions20261127 JacobiDKBilateral20261127 JacobiFrechet20261127 KreinBilateralJacobi20261127 JacobiCauchyResolventCoefficients20261129 JacobiPropagation20261127 RecurrenceAllOrder20261127 JacobiFourier20261127 JacobiExpFrechet20261127 JacobiDuhamel20261127; do
  src="$module.lean"
  dst="EulerianGrothendieck/$module.lean"
  git ls-files --error-unmatch "$src" >/dev/null
  if test -e "$dst"; then cmp "$src" "$dst"; else cp "$src" "$dst"; fi
  cmp "$src" "$dst"
done
# The existing bilateral operator imports M16's certified diagonal L2 realization.
mkdir -p Manuscript16
src="../Manuscript16/V166L2SpectralInverse.lean"
dst="Manuscript16/V166L2SpectralInverse.lean"
git ls-files --error-unmatch "$src" >/dev/null
if test -e "$dst"; then cmp "$src" "$dst"; else cp "$src" "$dst"; fi
cmp "$src" "$dst"
if ! grep -Fxq 'name = "Manuscript16"' lakefile.toml; then
  printf '\n[[lean_lib]]\nname = "Manuscript16"\nroots = ["Manuscript16.V166L2SpectralInverse"]\n' >> lakefile.toml
fi
python3 scripts/m12_stage_lp_compat.py
lake exe cache get

