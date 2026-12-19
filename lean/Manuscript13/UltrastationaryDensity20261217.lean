import Mathlib
import GegenbauerFock.Section4Resolvent

/-! M13 Corollary 4.7, 25 November CROSS_CONNECTIONS.
Reuse the certified three-dimensional radial resolvent and sphere positivity.
The outgoing limiting absorption principle and identification with the
selfadjoint Euclidean Laplacian remain classical inputs, not new proofs.
The phase is realized on actual complex L² of Euclidean three-space.
-/
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate BigOperators
namespace Manuscript13.UltrastationaryDensity20261217
open GegenbauerFock.Section4Resolvent
open GegenbauerFock.Manuscript13 (rE Φ)

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev H (μ : Measure X) := Lp ℂ 2 μ

-- Three-dimensional specialization of the audited multiplication construction
-- in MellinPlancherelMultiplier20261124 (whose domain type is fixed to ℝ).
theorem mul_mem {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (f : H μ) :
    MemLp (fun x => m x * f x) 2 μ := by
  apply (Lp.memLp ((C : ℂ) • f)).mono
  · exact hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
  · filter_upwards [hb, Lp.coeFn_smul (C : ℂ) f] with x hx he
    rw [norm_mul]
    change (((C : ℂ) • f) x) = (C : ℂ) * f x at he
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def mulFun {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (f : H μ) : H μ :=
  (mul_mem m hm C hC hb f).toLp _

theorem mulFun_ae {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (f : H μ) :
    (fun x => mulFun m hm C hC hb f x) =ᵐ[μ] (fun x => m x * f x) :=
  (mul_mem m hm C hC hb f).coeFn_toLp

theorem mulFun_bound {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (f : H μ) :
    ‖mulFun m hm C hC hb f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulFun_ae m hm C hC hb f, hb] with x hx hbx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hbx (norm_nonneg _)

def mulLinear {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) : H μ →ₗ[ℂ] H μ where
  toFun := mulFun m hm C hC hb
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mulFun_ae m hm C hC hb (f+g), mulFun_ae m hm C hC hb f,
      mulFun_ae m hm C hC hb g, Lp.coeFn_add f g,
      Lp.coeFn_add (mulFun m hm C hC hb f) (mulFun m hm C hC hb g)] with x hfg hf hg hadd hout
    rw [hfg, hout]
    change (f+g) x = f x + g x at hadd
    change m x * (f+g) x = mulFun m hm C hC hb f x + mulFun m hm C hC hb g x
    rw [hadd, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mulFun_ae m hm C hC hb (c • f), mulFun_ae m hm C hC hb f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (mulFun m hm C hC hb f)] with x hcf hf hsm hout
    change mulFun m hm C hC hb (c • f) x = (c • mulFun m hm C hC hb f) x
    rw [hcf, hout]
    change (c • f) x = c * f x at hsm
    change m x * (c • f) x = c * mulFun m hm C hC hb f x
    rw [hsm, hf]
    ring

def mulOperator {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) : H μ →L[ℂ] H μ :=
  (mulLinear m hm C hC hb).mkContinuous C (mulFun_bound m hm C hC hb)

theorem mulOperator_ae {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) (f : H μ) :
    (fun x => mulOperator m hm C hC hb f x) =ᵐ[μ] (fun x => m x * f x) :=
  mulFun_ae m hm C hC hb f

theorem mulOperator_norm_le {μ : Measure X} (m : X → ℂ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) :
    ‖mulOperator m hm C hC hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (mulFun_bound m hm C hC hb)


def phase (χ : X → ℝ) (ω : ℝ) (x : X) : ℂ :=
  Complex.exp (Complex.I * ((ω*χ x : ℝ) : ℂ))

theorem phase_norm (χ : X → ℝ) (ω : ℝ) (x : X) : ‖phase χ ω x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_conj (χ : X → ℝ) (ω : ℝ) (x : X) :
    conj (phase χ ω x) = phase χ (-ω) x := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal] <;> ring

theorem phase_add (χ : X → ℝ) (p q : ℝ) (x : X) :
    phase χ (p+q) x = phase χ p x * phase χ q x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_zero (χ : X → ℝ) (x : X) : phase χ 0 x = 1 := by simp [phase]

theorem phase_unit (χ : X → ℝ) (ω : ℝ) (x : X) :
    phase χ ω x * conj (phase χ ω x) = 1 := by
  rw [phase_conj, ← phase_add, add_neg_cancel, phase_zero]

def gauge (χ : X → ℝ) (hχ : Continuous χ) (ω : ℝ) : H volume →L[ℂ] H volume :=
  mulOperator (phase χ ω) (by unfold phase; fun_prop) 1 zero_le_one
    (Eventually.of_forall (fun x => (phase_norm χ ω x).le))

theorem gauge_ae (χ : X → ℝ) (hχ : Continuous χ) (ω : ℝ) (f : H volume) :
    (fun x => gauge χ hχ ω f x) =ᵐ[volume] (fun x => phase χ ω x * f x) :=
  mulOperator_ae _ _ _ _ _ f

theorem gauge_add (χ : X → ℝ) (hχ : Continuous χ) (p q : ℝ) (f : H volume) :
    gauge χ hχ (p+q) f = gauge χ hχ p (gauge χ hχ q f) := by
  apply Lp.ext
  filter_upwards [gauge_ae χ hχ (p+q) f,gauge_ae χ hχ p (gauge χ hχ q f),
    gauge_ae χ hχ q f] with x h1 h2 h3
  rw [h1,h2,h3,phase_add,mul_assoc]

theorem gauge_zero (χ : X → ℝ) (hχ : Continuous χ) (f : H volume) :
    gauge χ hχ 0 f = f := by
  apply Lp.ext
  filter_upwards [gauge_ae χ hχ 0 f] with x hx
  rw [hx,phase_zero,one_mul]

theorem gauge_inverse (χ : X → ℝ) (hχ : Continuous χ) (q : ℝ) (f : H volume) :
    gauge χ hχ (-q) (gauge χ hχ q f) = f := by
  rw [← gauge_add,neg_add_cancel,gauge_zero]

theorem gauge_contraction (χ : X → ℝ) (hχ : Continuous χ) (q : ℝ) :
    ‖gauge χ hχ q‖ ≤ 1 := mulOperator_norm_le _ _ _ _ _

theorem gauge_isometry (χ : X → ℝ) (hχ : Continuous χ) (q : ℝ) (f : H volume) :
    ‖gauge χ hχ q f‖ = ‖f‖ := by
  have hb (p : ℝ) (g : H volume) : ‖gauge χ hχ p g‖ ≤ ‖g‖ := by
    calc
      _ ≤ ‖gauge χ hχ p‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (gauge_contraction χ hχ p) (norm_nonneg g)
  apply le_antisymm (hb q f)
  simpa only [gauge_inverse] using hb (-q) (gauge χ hχ q f)

def gaugeUnitary (χ : X → ℝ) (hχ : Continuous χ) (q : ℝ) : H volume ≃ₗᵢ[ℂ] H volume where
  toLinearEquiv :=
    { toLinearMap := (gauge χ hχ q).toLinearMap
      invFun := gauge χ hχ (-q)
      left_inv := gauge_inverse χ hχ q
      right_inv := by
        intro f
        simpa using gauge_inverse χ hχ (-q) f }
  norm_map' := gauge_isometry χ hχ q

/-- Phase multiplication of an actual two-variable kernel. -/
def twist (χ : X → ℝ) (ω : ℝ) (F : X → X → ℂ) (x y : X) : ℂ :=
  phase χ ω x * conj (phase χ ω y) * F x y

def adjKernel (F : X → X → ℂ) (x y : X) : ℂ := conj (F y x)

def imagKernel (F : X → X → ℂ) (x y : X) : ℂ :=
  (F x y - adjKernel F x y) / (2 * Complex.I)

theorem adj_twist (χ : X → ℝ) (ω : ℝ) (F : X → X → ℂ) (x y : X) :
    adjKernel (twist χ ω F) x y = twist χ ω (adjKernel F) x y := by
  simp only [adjKernel, twist, map_mul, phase_conj, neg_neg] <;> ring

theorem imag_twist (χ : X → ℝ) (ω : ℝ) (F : X → X → ℂ) (x y : X) :
    imagKernel (twist χ ω F) x y = twist χ ω (imagKernel F) x y := by
  unfold imagKernel
  rw [adj_twist]
  simp only [twist]
  ring

theorem phase_difference (χ : X → ℝ) (ω : ℝ) (x y : X) :
    phase χ ω x * conj (phase χ ω y) =
      Complex.exp (Complex.I * ((ω*(χ x-χ y) : ℝ) : ℂ)) := by
  rw [phase_conj]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twist_diagonal (χ : X → ℝ) (ω : ℝ) (F : X → X → ℂ) (x : X) :
    twist χ ω F x x = F x x := by rw [twist, phase_unit, one_mul]

theorem symmetric_imag (F : X → X → ℂ) (hF : ∀ x y, F x y = F y x) (x y : X) :
    imagKernel F x y = ((F x y).im : ℂ) := by
  unfold imagKernel adjKernel
  rw [← hF x y]
  apply (div_eq_iff (by norm_num : (2 * Complex.I : ℂ) ≠ 0)).2
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

def freeGreen (Y : ℝ → ℝ → ℝ) (k : ℝ) (x y : X) : ℂ :=
  Gout Y 3 k ‖x-y‖

theorem freeGreen_symm (Y : ℝ → ℝ → ℝ) (k : ℝ) (x y : X) :
    freeGreen Y k x y = freeGreen Y k y x := by
  unfold freeGreen
  rw [norm_sub_rev]

theorem gauged_green (Y : ℝ → ℝ → ℝ)
    (hY : ∀ t : ℝ, 0 < t → Y (1 / 2) t = -(Real.sqrt (2 / (Real.pi * t)) * Real.cos t))
    (χ : X → ℝ) (ω k : ℝ) (hk : 0 < k) (x y : X) (hxy : x ≠ y) :
    twist χ ω (freeGreen Y k) x y =
      Complex.exp (Complex.I * ((ω*(χ x-χ y) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * k * ‖x-y‖) / (4 * Real.pi * ‖x-y‖)) := by
  rw [twist, phase_difference, freeGreen, Gout_three Y hY hk (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]

theorem gauged_eulerian_offdiag (Y : ℝ → ℝ → ℝ)
    (χ : X → ℝ) (ω : ℝ) (x y : X) (hxy : x ≠ y) :
    ((8 * Real.pi : ℝ) : ℂ) * imagKernel (twist χ ω (freeGreen Y (1/2))) x y =
      twist χ ω (fun a b => rE (‖a-b‖ : ℂ)) x y := by
  rw [imag_twist, twist, symmetric_imag _ (freeGreen_symm Y (1/2)), freeGreen]
  have he := (corollary_4_2 Y (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).1
  simp only [twist, he]
  push_cast
  ring

theorem eulerian_diagonal (Y : ℝ → ℝ → ℝ) (χ : X → ℝ) (ω : ℝ) (x : X) :
    twist χ ω (fun a b => rE (‖a-b‖ : ℂ)) x x = 1 := by
  rw [twist_diagonal, sub_self, norm_zero, Complex.ofReal_zero]
  exact (corollary_4_2_origin Y).1

/-- Preserve the exact positive quadratic form, without reproving the
classical positive-definiteness theorem of Proposition 4.4. -/
theorem twist_quadratic (χ : X → ℝ) (ω : ℝ) (F : X → X → ℂ)
    (N : ℕ) (xs : Fin N → X) (a : Fin N → ℂ) :
    (∑ j, ∑ l, a j * conj (a l) * twist χ ω F (xs j) (xs l)) =
      ∑ j, ∑ l, (a j * phase χ ω (xs j)) *
        conj (a l * phase χ ω (xs l)) * F (xs j) (xs l) := by
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  simp only [twist, map_mul]
  ring

theorem gauged_density_positive (Y : ℝ → ℝ → ℝ) (χ : X → ℝ) (ω k : ℝ)
    (hk : 0 < k) {σ : Measure (Metric.sphere (0 : X) 1)} (hσ : ZonalMarginal 3 σ)
    (N : ℕ) (xs : Fin N → X) (a : Fin N → ℂ) :
    (∑ j, ∑ l, a j * conj (a l) * twist χ ω (K 3 k) (xs j) (xs l)).im = 0 ∧
    0 ≤ (∑ j, ∑ l, a j * conj (a l) * twist χ ω (K 3 k) (xs j) (xs l)).re := by
  rw [twist_quadratic]
  exact (proposition_4_4 Y (by norm_num : 3 ≤ 3) hk hσ).2.2.2.2 N xs
    (fun j => a j * phase χ ω (xs j))

end Manuscript13.UltrastationaryDensity20261217
end

#print axioms Manuscript13.UltrastationaryDensity20261217.mul_mem
#print axioms Manuscript13.UltrastationaryDensity20261217.mulFun
#print axioms Manuscript13.UltrastationaryDensity20261217.mulFun_ae
#print axioms Manuscript13.UltrastationaryDensity20261217.mulFun_bound
#print axioms Manuscript13.UltrastationaryDensity20261217.mulLinear
#print axioms Manuscript13.UltrastationaryDensity20261217.mulOperator
#print axioms Manuscript13.UltrastationaryDensity20261217.mulOperator_ae
#print axioms Manuscript13.UltrastationaryDensity20261217.mulOperator_norm_le
#print axioms Manuscript13.UltrastationaryDensity20261217.phase
#print axioms Manuscript13.UltrastationaryDensity20261217.phase_norm
#print axioms Manuscript13.UltrastationaryDensity20261217.phase_conj
#print axioms Manuscript13.UltrastationaryDensity20261217.phase_add
#print axioms Manuscript13.UltrastationaryDensity20261217.phase_zero
#print axioms Manuscript13.UltrastationaryDensity20261217.phase_unit
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge_ae
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge_add
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge_zero
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge_inverse
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge_contraction
#print axioms Manuscript13.UltrastationaryDensity20261217.gauge_isometry
#print axioms Manuscript13.UltrastationaryDensity20261217.gaugeUnitary
#print axioms Manuscript13.UltrastationaryDensity20261217.twist
#print axioms Manuscript13.UltrastationaryDensity20261217.adjKernel
#print axioms Manuscript13.UltrastationaryDensity20261217.imagKernel
#print axioms Manuscript13.UltrastationaryDensity20261217.adj_twist
#print axioms Manuscript13.UltrastationaryDensity20261217.imag_twist
#print axioms Manuscript13.UltrastationaryDensity20261217.phase_difference
#print axioms Manuscript13.UltrastationaryDensity20261217.twist_diagonal
#print axioms Manuscript13.UltrastationaryDensity20261217.symmetric_imag
#print axioms Manuscript13.UltrastationaryDensity20261217.freeGreen
#print axioms Manuscript13.UltrastationaryDensity20261217.freeGreen_symm
#print axioms Manuscript13.UltrastationaryDensity20261217.gauged_green
#print axioms Manuscript13.UltrastationaryDensity20261217.gauged_eulerian_offdiag
#print axioms Manuscript13.UltrastationaryDensity20261217.eulerian_diagonal
#print axioms Manuscript13.UltrastationaryDensity20261217.twist_quadratic
#print axioms Manuscript13.UltrastationaryDensity20261217.gauged_density_positive
