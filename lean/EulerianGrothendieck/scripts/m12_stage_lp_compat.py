"""Adapt two proof applications to Mathlib f897ebcf in the staged M16 copy.
The original source and every declaration type remain unchanged.
"""
from pathlib import Path

p = Path("Manuscript16/V166L2SpectralInverse.lean")
s = p.read_text()
a = "    apply (lp.memℓp ((M : ℂ) • x)).mono'\n    intro i\n"
b = """    apply memℓp_gen
    refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _) ?_
      ((lp.memℓp ((M : ℂ) • x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
    intro i
    apply Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
"""
c = "      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)\n      intro i\n"
d = """      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      apply lp.norm_le_of_tsum_le hp (norm_nonneg _)
      rw [lp.norm_rpow_eq_tsum hp ((M : ℂ) • x)]
      apply Summable.tsum_le_tsum
      · intro i
        apply Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
"""
# Keep the original pointwise bound and indent it inside the first subgoal.
tail = """      change ‖d i * x i‖ ≤ ‖(M : ℂ) * x i‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)
"""
assert s.count(a) == 1 and s.count(c + tail) == 1
s = s.replace(a, b, 1)
s = s.replace(c + tail, d + "".join("  " + line + "\n" for line in tail.splitlines()) + """      · exact (lp.memℓp (diagonalVector d M hM hd x)).summable hp
      · exact (lp.memℓp ((M : ℂ) • x)).summable hp
""", 1)
p.write_text(s)

# The root project has a different elaboration budget. In the pinned
# environment the opposite scalar action in powerD exceeds the default
# 20,000 typeclass heartbeats. Increase only the elaboration budgets of
# the staged operator modules; do not change any mathematical statement.
for module in sorted(Path("EulerianGrothendieck").glob("*.lean")):
    original = Path(module.name)
    if not original.is_file():
        continue
    staged = module.read_text()
    assert staged == original.read_text(), module
    lines = staged.splitlines(keepends=True)
    imports = [i for i, line in enumerate(lines) if line.startswith("import ")]
    assert imports, module
    i = imports[-1] + 1
    lines[i:i] = ["\nset_option maxHeartbeats 6000000\n",
                  "set_option synthInstance.maxHeartbeats 1000000\n"]
    module.write_text("".join(lines))
