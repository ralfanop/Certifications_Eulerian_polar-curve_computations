"""Adapt two proof applications to Mathlib f897ebcf in the staged M16 copy.
The original source and every declaration type remain unchanged.
"""
from pathlib import Path

# Some older workflows stage the frozen-inverse subset directly instead
# of using stage.sh. Include the two later dependencies from their
# tracked originals before applying pinned-toolchain compatibility.
for name in ("KreinEditorialAlgebra", "KreinExponential20261127"):
    original = Path(name + ".lean")
    staged = Path("EulerianGrothendieck") / original.name
    assert original.is_file(), original
    if staged.is_file():
        assert staged.read_bytes() == original.read_bytes(), staged
    else:
        staged.parent.mkdir(parents=True, exist_ok=True)
        staged.write_bytes(original.read_bytes())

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

# Mathlib f897ebcf takes the base field as an explicit argument to
# NormedSpace.exp. Preserve the original scalar field of each expression.
import re

def explicit_exp(source, field):
    # Never rewrite qualified Real.exp / Complex.exp or lemma names.
    return re.sub(r"(?<![\w.])exp(?=\s+(?:\(|[A-Z]))", "NormedSpace.exp " + field, source)

for name, field in (
    ("JacobiDuhamel20261127", "ℝ"),
    ("JacobiExpFrechet20261127", "ℝ"),
    ("JacobiPropagation20261127", "ℂ"),
):
    q = Path("EulerianGrothendieck") / (name + ".lean")
    u = q.read_text()
    v = explicit_exp(u, field).replace("(exp :", "(NormedSpace.exp " + field + " :")
    assert v != u, name
    q.write_text(v)

q = Path("EulerianGrothendieck/JacobiFourier20261127.lean")
u = q.read_text()
marker = "theorem jacobi_unitary"
assert u.count(marker) == 1
a, b = u.split(marker, 1)
q.write_text(explicit_exp(a, "ℝ") + marker + explicit_exp(b, "ℂ"))

# The pinned parametric integral theorem uses a ball of positive radius,
# rather than an arbitrary neighborhood set. The globally valid
# derivative bound permits the unit ball without additional hypotheses.
u = q.read_text()
u = u.replace("Unitary.mem_iff", "unitary.mem_iff")
old = """(s := Set.univ) (F' := integrandD w) (bound := fun t => ‖w t‖ * |t|)
    univ_mem (Eventually.of_forall hm) hi hdm"""
new = """(ε := (1:ℝ)) (F' := integrandD w) (bound := fun t => ‖w t‖ * |t|)
    zero_lt_one (Eventually.of_forall hm) hi hdm"""
assert u.count(old) == 1
q.write_text(u.replace(old, new))

# Mathlib 4.24 uses EMetric.ball for extended-metric balls.
u = q.read_text()
assert u.count("Metric.eball") == 4
q.write_text(u.replace("Metric.eball", "EMetric.ball"))

# The scalar field of exp_eq_tsum is implicit in the pinned revision.
q = Path("EulerianGrothendieck/JacobiPropagation20261127.lean")
u = q.read_text()
for field in ("ℂ", "ℝ"):
    old = "NormedSpace.exp_eq_tsum " + field
    assert u.count(old) == 1
    u = u.replace(old, "NormedSpace.exp_eq_tsum (𝕂 := " + field + ")")
q.write_text(u)

# Pinned Mathlib retains the snake_case interval integral finite-sum lemma.
q = Path("EulerianGrothendieck/JacobiCauchyResolventCoefficients20261129.lean")
u = q.read_text()
assert u.count("intervalIntegral.integral_finsetSum") == 1
q.write_text(u.replace("intervalIntegral.integral_finsetSum", "intervalIntegral.integral_finset_sum"))


# Only six declarations of the already audited 4.35 operator chain
# enter the literal frozen inverse proof. Compile these exact source
# slices in the pinned 4.24 environment, with their original names,
# rather than pulling in unrelated high-derivative API dependencies.
# The complete original operator modules remain tracked and are
# separately audited in their original toolchain. No theorem is
# replaced by an axiom or omitted from those original audits.
def exact_decl(module, name):
    src = Path(module + ".lean").read_text()
    m = re.search(r"^(?:theorem|def) " + re.escape(name) + r"\b[\s\S]*?(?=\n(?:theorem |def |abbrev |private theorem |end |/--|#print)|\Z)", src, re.M)
    assert m, (module, name)
    assert "sorry" not in m[0] and "admit" not in m[0]
    return m[0].rstrip() + "\n\n"

parts = ["import EulerianGrothendieck.JacobiResolventWeights20261127\n"
         "import EulerianGrothendieck.JacobiPropagation20261127\n"
         "import Mathlib.Analysis.Normed.Algebra.Spectrum\n"
         "import Mathlib.Analysis.Analytic.Constructions\n"
         "set_option maxHeartbeats 6000000\n"
         "set_option synthInstance.maxHeartbeats 1000000\n"
         "noncomputable section\nopen Filter Set Finset\n"
         "open scoped Topology ENNReal\n"
         "open M12BilateralJacobi M12JacobiResolventWeights\n"]
for ns, module, names in [
    ("M12AnalyticResolvent", "JacobiAnalyticResolvent20261130", ["resolvent_inverse_equations"]),
    ("M12CauchyResolventCoefficients", "JacobiCauchyResolventCoefficients20261129", ["resolvent_perturbation"]),
    ("M12GeneralContourJets", "JacobiGeneralContourJets20261201", ["uniform_decay_rate", "uniform_resolvent_entry_decay"]),
    ("M12GeneralContourComposition", "JacobiGeneralContourComposition20261201", ["operator_apply_kernel", "actual_resolvent_holomorphic"]),
]:
    parts.append("namespace " + ns + "\n")
    for name in names:
        decl = exact_decl(module, name)
        if name == "operator_apply_kernel":
            # In pinned Mathlib, convert closes the definitional second goal.
            # Retain the original theorem and first equality proof.
            old = "    · rfl\n  let e : ℤ ≃ ℤ :="
            new = "  let e : ℤ ≃ ℤ :="
            assert decl.count(old) == 1
            decl = decl.replace(old, new, 1)
        parts.append(decl)
    parts.append("end " + ns + "\n")
Path("EulerianGrothendieck/M12FrozenKernelPrerequisites20261206.lean").write_text("".join(parts))

# Reuse the certified bilateral exponential declarations in the pinned
# project. Only the explicit base-field argument changes.
q = Path("EulerianGrothendieck/KreinExponential20261127.lean")
u = q.read_text()
assert u.count("NormedSpace.exp ((t:ℂ) • J u)") == 1
u = u.replace("NormedSpace.exp ((t:ℂ) • J u)", "NormedSpace.exp ℂ ((t:ℂ) • J u)")
assert u.count("NormedSpace.exp_eq_tsum ℂ") == 1
u = u.replace("NormedSpace.exp_eq_tsum ℂ", "NormedSpace.exp_eq_tsum (𝕂 := ℂ)")
q.write_text(u)

# Mathlib f897ebcf predates SemiconjBy.tsum_right. Transport the
# two existing HasSum proofs under continuous left/right multiplication
# and apply uniqueness of the sum. This changes no declaration type
# of the original module.
q = Path("EulerianGrothendieck/KreinExponential20261127.lean")
u = q.read_text()
marker = "def E (u : Bonds)"
assert u.count(marker) == 1
helper = """theorem semiconj_tsum_compat (A : Op) (f g : ℕ → Op)
    (hf : Summable f) (hg : Summable g)
    (h : ∀ n, SemiconjBy A (f n) (g n)) :
    SemiconjBy A (∑' n, f n) (∑' n, g n) := by
  change A * (∑' n, f n) = (∑' n, g n) * A
  have hleft : HasSum (fun n => A * f n) (A * ∑' n, f n) :=
    hf.hasSum.mul_left A
  have hright : HasSum (fun n => g n * A) ((∑' n, g n) * A) :=
    hg.hasSum.mul_right A
  have he : (fun n => A * f n) = (fun n => g n * A) := by
    funext n
    exact h n
  rw [he] at hleft
  exact hleft.unique hright

"""
u = u.replace(marker, helper + marker, 1)
old = """  exact SemiconjBy.tsum_right S0 (NormedSpace.expSeries_summable' (𝕂 := ℂ) _)
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) _) (fun n => (h.pow_right n).smul_right _)"""
new = """  exact semiconj_tsum_compat S0 _ _ (NormedSpace.expSeries_summable' (𝕂 := ℂ) _)
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) _) (fun n => by
      change S0 * _ = _ * S0
      rw [mul_smul_comm, smul_mul_assoc, h.pow_right n])"""
assert u.count(old) == 1
q.write_text(u.replace(old, new, 1))


# The normalized Taylor product is already proved in the root project.
# Reuse its exact source declarations in the pinned cutoff environment
# without importing the unrelated exterior-disk specialization.
core = ("import EulerianGrothendieck.KreinBilateralJacobi20261127\n"
        "import Mathlib.Analysis.Analytic.Constructions\n"
        "import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas\n"
        "set_option maxHeartbeats 6000000\n"
        "set_option synthInstance.maxHeartbeats 1000000\n"
        "noncomputable section\nopen Filter Finset\n"
        "open scoped Topology\n"
        "namespace M12NormalizedCauchy\nopen M12BilateralJacobi\n")
for name in ("taylor", "factorial_scalar_identity", "taylor_zero",
             "taylor_const", "taylor_congr", "taylor_product"):
    core += exact_decl("JacobiNormalizedCauchy20261130", name)
core += "end M12NormalizedCauchy\n"
Path("EulerianGrothendieck/M12NormalizedTaylorCore20261215.lean").write_text(core)
