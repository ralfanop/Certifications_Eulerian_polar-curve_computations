import M15_V607F_ProperSource
import M15_V607F_PolynomialSourceExpansion

/-! Extract a finite inverse-generator polynomial from the integral
source without treating the variable x/u as a constant. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry.RayData
open M15.VolterraCoefficients M15.VolterraRemainder
variable {k : ℝ} {n : ℕ} {c q : ℂ} (d : RayData k n c 0 q)

def inversePotentialProfile (a : ℕ → ℂ) (x : ℝ) (j : ℕ) (u : ℝ) : ℂ :=
  a j * ((x / max x u : ℝ):ℂ)^j

theorem inversePotentialProfile_meas (a : ℕ → ℂ) (x : ℝ) (j : ℕ) :
    StronglyMeasurable (inversePotentialProfile a x j) :=
  stronglyMeasurable_const.mul (((Complex.continuous_ofReal.measurable.comp
    (measurable_const.div (continuous_const.max continuous_id).measurable)).pow_const j).stronglyMeasurable)

theorem inversePotentialProfile_bound (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (j : ℕ) (u : ℝ) :
    ‖inversePotentialProfile a x j u‖ ≤ ‖a j‖ := by
  have hp := hx.trans_le (le_max_left x u)
  have hn : 0 ≤ x/max x u := div_nonneg hx.le hp.le
  have hle : x/max x u ≤ 1 := (div_le_one hp).mpr (le_max_left _ _)
  unfold inversePotentialProfile
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hn hle) (norm_nonneg _)).trans_eq (mul_one _)

def inversePotentialPolynomial (a : ℕ → ℂ) (x : ℝ) (L : ℕ) (u : ℝ) : ℂ[X] :=
  ∑ j ∈ Finset.range (L+1), Polynomial.C (inversePotentialProfile a x j u)*Polynomial.X^j

theorem inversePotentialPolynomial_degree (a : ℕ → ℂ) (x : ℝ) (L : ℕ) (u : ℝ) :
    (inversePotentialPolynomial a x L u).natDegree ≤ L := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)

theorem inversePotentialPolynomial_coeff (a : ℕ → ℂ) (x : ℝ) (L j : ℕ) (u : ℝ) :
    (inversePotentialPolynomial a x L u).coeff j =
      if j ≤ L then inversePotentialProfile a x j u else 0 := by
  classical
  unfold inversePotentialPolynomial
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

theorem inversePotentialPolynomial_admissible (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (L : ℕ) :
    PolynomialAdmissible (Ici x) (inversePotentialPolynomial a x L) := by
  intro j
  simp only [inversePotentialPolynomial_coeff]
  by_cases h : j ≤ L
  · simp only [if_pos h]
    exact ⟨inversePotentialProfile_meas a x j,‖a j‖,norm_nonneg _,fun u _ => inversePotentialProfile_bound a hx j u⟩
  · simp only [if_neg h]
    exact admissible_zero _

theorem inversePotentialPolynomial_eval (a : ℕ → ℂ) {x u : ℝ} (hx : 0 < x) (hu : x ≤ u) (L : ℕ) :
    (inversePotentialPolynomial a x L u).eval ((x:ℂ)⁻¹) =
      ∑ j ∈ Finset.range (L+1), a j*(u:ℂ)⁻¹^j := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast (hx.trans_le hu).ne'
  unfold inversePotentialPolynomial
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply Finset.sum_congr rfl; intro j hj
  unfold inversePotentialProfile
  rw [max_eq_right hu,Complex.ofReal_div,mul_assoc,← mul_pow]
  congr 2
  field_simp [hx',hu'] <;> ring

def properSourcePolynomial (a : ℕ → ℂ) (x : ℝ) (L : ℕ) (t : ℝ) : ℂ[X] :=
  Polynomial.C ((rayScale (scaledGenerator k d.hk.le n) x t:ℂ)^3) *
    polynomialKernel (volume.restrict (Ioi x)) d.causalPhase (d.properDensity x)
      (inversePotentialPolynomial a x L) L t

theorem properSourcePolynomial_degree (a : ℕ → ℂ) (x : ℝ) (L : ℕ) (t : ℝ) :
    (d.properSourcePolynomial a x L t).natDegree ≤ L := by
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  exact polynomialKernel_degree _ _ _ _ _ _

theorem properSourcePolynomial_coeff (a : ℕ → ℂ) (x : ℝ) (L j : ℕ) (t : ℝ) :
    (d.properSourcePolynomial a x L t).coeff j =
      if j ≤ L then d.properSource x (inversePotentialProfile a x j) t else 0 := by
  unfold properSourcePolynomial
  rw [Polynomial.coeff_C_mul,polynomialKernel_coeff]
  split_ifs with h
  · simp only [inversePotentialPolynomial_coeff,if_pos h,properSource]
  · simp

theorem properSourcePolynomial_admissible (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (L : ℕ) :
    PolynomialAdmissible (Ici x) (d.properSourcePolynomial a x L) := by
  intro j
  simp only [properSourcePolynomial_coeff]
  by_cases h : j ≤ L
  · simp only [if_pos h]
    refine ⟨d.properSource_meas x _ (inversePotentialProfile_meas a x j),‖a j‖/3,by positivity,fun u hu => ?_⟩
    exact d.properSource_bound hx _ (inversePotentialProfile_meas a x j) (norm_nonneg _)
      (fun v _ => inversePotentialProfile_bound a hx j v) u hu
  · simp only [if_neg h]
    exact admissible_zero _

theorem properSourcePolynomial_eval (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (L : ℕ) (t : ℝ) (z : ℂ) :
    (d.properSourcePolynomial a x L t).eval z =
      d.properSource x (fun u => (inversePotentialPolynomial a x L u).eval z) t := by
  have hs : ∀ᵐ u ∂volume.restrict (Ioi x), u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  unfold properSourcePolynomial properSource
  rw [Polynomial.eval_mul,Polynomial.eval_C,
    polynomialKernel_eval _ _ _ _ _ _ d.causalPhase_meas d.causalPhase_norm
      (d.properDensity_mass hx le_rfl).1 hs (inversePotentialPolynomial_admissible a hx L)
      (inversePotentialPolynomial_degree a x L)]

theorem inversePotentialPolynomial_eval_meas (a : ℕ → ℂ) (x : ℝ) (L : ℕ) (z : ℂ) :
    StronglyMeasurable (fun u => (inversePotentialPolynomial a x L u).eval z) := by
  simp only [inversePotentialPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact Finset.stronglyMeasurable_sum _ (fun j _ => (inversePotentialProfile_meas a x j).mul stronglyMeasurable_const)

theorem inversePotentialPolynomial_eval_bound (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (L : ℕ)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (u : ℝ) :
    ‖(inversePotentialPolynomial a x L u).eval z‖ ≤ ∑ j ∈ Finset.range (L+1), ‖a j‖ := by
  simp only [inversePotentialPolynomial,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro j hj
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (inversePotentialProfile_bound a hx j u) (pow_le_one₀ (norm_nonneg _) hz)
    (by positivity) (norm_nonneg _)).trans_eq (mul_one _)

/-- Uniform error inherited from a concrete potential estimate on the
whole tail. No unproved asymptotic statement about the source is used. -/
theorem properSourcePolynomial_error (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (hd : d.R ≤ x)
    (L : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hb : ∀ u ≥ x, ‖d.normalizedPotential x u‖ ≤ C)
    (he : ∀ u ≥ x, ‖d.normalizedPotential x u-∑ j ∈ Finset.range (L+1), a j*(u:ℂ)⁻¹^j‖ ≤ ε)
    (t : ℝ) (ht : x ≤ t) :
    ‖d.riccatiBase x (rayScale (scaledGenerator k d.hk.le n) x) t-
        (d.properSourcePolynomial a x L t).eval ((x:ℂ)⁻¹)‖ ≤ ε/3 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hz : ‖(x:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hx0.le,← one_div]
    exact (div_le_one hx0).mpr hx
  let v := fun u => (inversePotentialPolynomial a x L u).eval ((x:ℂ)⁻¹)
  have hv : Admissible (Ici x) v := ⟨inversePotentialPolynomial_eval_meas a x L _,_,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun u _ => inversePotentialPolynomial_eval_bound a hx0 L _ hz u⟩
  rw [← d.properSource_actual hx0 hd, d.properSourcePolynomial_eval a hx0 L]
  apply d.properSource_difference hx0 _ _ ⟨d.normalizedPotential_meas hd,C,hC,hb⟩ hv hε _ t ht
  intro u hu
  change ‖d.normalizedPotential x u-(inversePotentialPolynomial a x L u).eval ((x:ℂ)⁻¹)‖ ≤ ε
  rw [inversePotentialPolynomial_eval a hx0 hu]
  exact he u hu

end M15.Normalized.ComplexGeometry.RayData
