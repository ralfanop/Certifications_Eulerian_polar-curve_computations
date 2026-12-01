import Manuscript15.ReducedScalarIntegratedForm20261201

/-! M15 §11.10: quantitative two-sided equivalence of the actual
weighted scalar form and the unweighted periodic H1 density.
No assumption of the desired equivalence. Integrability and a
positive lower / finite upper bound for the scale factor are explicit. -/
noncomputable section
open MeasureTheory Set
namespace Manuscript15.ReducedScalarNormEquivalence20261201
open Manuscript15.ReducedScalarCoercivity20261201
open Manuscript15.ReducedScalarIntegratedForm20261201

theorem K_antitone (m a A z Z : ℝ) (hm : 8 ≤ m) (ha : 0 < a)
    (hA : a ≤ A) (hz : 0 ≤ z) (hZ : z ≤ Z) :
    K m A Z ≤ K m a z := by
  have hmp : 0 < m := by linarith
  have hnum : 0 < m-3 := by linarith
  have hA' : 0 < A := ha.trans_le hA
  have hz' : 0 ≤ Z := hz.trans hZ
  have hd1 : 0 < m-3+9*z := by linarith
  have hd2 : 0 < m-3+9*Z := by linarith
  have hp1 : 0 < 2*m*a^2*(m-3+9*z) := by positivity
  have hp2 : 0 < 2*m*A^2*(m-3+9*Z) := by positivity
  have hs : a^2 ≤ A^2 := (sq_le_sq₀ ha.le hA'.le).2 hA
  have hd : 2*m*a^2*(m-3+9*z) ≤ 2*m*A^2*(m-3+9*Z) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
      (by linarith) hd1.le (by positivity)
  unfold K
  exact (div_le_div_iff₀ hp2 hp1).2 (mul_le_mul_of_nonneg_left hd hnum.le)

theorem K_bounds (m a amin amax z : ℝ) (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : amin ≤ a) (hA : a ≤ amax) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    K m amax 1 ≤ K m a z ∧ K m a z ≤ K m amin 0 :=
  ⟨K_antitone m a amax z 1 hm (hmin.trans_le ha) hA hz hz1,
   K_antitone m amin a 0 z hm hmin ha zero_le_rfl hz⟩

theorem R_upper (m z : ℝ) (hm : 8 ≤ m) (hz : 0 ≤ z) :
    R m z ≤ m := by
  have h0 : m-3 ≠ 0 := by linarith
  calc
    _ ≤ R m 0 := R_decreasing m 0 z hm zero_le_rfl hz
    _ = m := by
      unfold R
      simp only [mul_zero,sub_zero,add_zero]
      field_simp [h0]

theorem V_bounds (m a amin amax z : ℝ) (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : amin ≤ a) (hA : a ≤ amax) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    K m amax 1 ≤ V m a z ∧ V m a z ≤ m*K m amin 0 := by
  have hK := (K_pos m a z hm (hmin.trans_le ha) hz).le
  have hb := K_bounds m a amin amax z hm hmin ha hA hz hz1
  have hR : 1 ≤ R m z := by linarith [R_uniform m z hm hz hz1]
  have hm0 : 0 ≤ m := by linarith
  rw [ratio m a z hm (hmin.trans_le ha) hz]
  constructor
  · calc
      _ ≤ K m a z := hb.1
      _ = K m a z*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hK
  · calc
      _ ≤ K m a z*m := mul_le_mul_of_nonneg_left (R_upper m z hm hz) hK
      _ = m*K m a z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.2 hm0

theorem density_equiv (m a amin amax z : ℝ) (F Fp : ℂ)
    (hm : 8 ≤ m) (hmin : 0 < amin)
    (ha : amin ≤ a) (hA : a ≤ amax) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    K m amax 1*(‖Fp‖^2+‖F‖^2) ≤ K m a z*‖Fp‖^2+V m a z*‖F‖^2 ∧
    K m a z*‖Fp‖^2+V m a z*‖F‖^2 ≤ m*K m amin 0*(‖Fp‖^2+‖F‖^2) := by
  have hb := K_bounds m a amin amax z hm hmin ha hA hz hz1
  have hv := V_bounds m a amin amax z hm hmin ha hA hz hz1
  have hK0 := (K_pos m amin 0 hm hmin zero_le_rfl).le
  have hm1 : 1 ≤ m := by linarith
  have hku : K m a z ≤ m*K m amin 0 := by
    calc
      _ ≤ K m amin 0 := hb.2
      _ = 1*K m amin 0 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm1 hK0
  constructor
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hb.1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hv.1 (sq_nonneg _))
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hku (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hv.2 (sq_nonneg _))

def unweightedEnergy (F Fp : ℝ → ℂ) (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, ‖Fp t‖^2+‖F t‖^2

theorem integrated_equiv (m amin amax T : ℝ) (a z : ℝ → ℝ)
    (F Fp : ℝ → ℂ) (hm : 8 ≤ m) (hmin : 0 < amin) (hT : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, amin ≤ a t ∧ a t ≤ amax)
    (hz : ∀ t ∈ Icc 0 T, 0 ≤ z t ∧ z t ≤ 1)
    (hi : IntervalIntegrable (fun t => ‖Fp t‖^2+‖F t‖^2) volume 0 T)
    (hj : IntervalIntegrable (fun t => K m (a t) (z t)*‖Fp t‖^2+
        V m (a t) (z t)*‖F t‖^2) volume 0 T) :
    K m amax 1*unweightedEnergy F Fp T ≤ form m a z F Fp T ∧
    form m a z F Fp T ≤ m*K m amin 0*unweightedEnergy F Fp T := by
  unfold unweightedEnergy form
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT (hi.const_mul _) hj
    intro t ht
    exact (density_equiv m (a t) amin amax (z t) (F t) (Fp t) hm hmin
      (ha t ht).1 (ha t ht).2 (hz t ht).1 (hz t ht).2).1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT hj (hi.const_mul _)
    intro t ht
    exact (density_equiv m (a t) amin amax (z t) (F t) (Fp t) hm hmin
      (ha t ht).1 (ha t ht).2 (hz t ht).1 (hz t ht).2).2

theorem equivalence_constants_positive (m amin amax : ℝ)
    (hm : 8 ≤ m) (hmin : 0 < amin) (hA : amin ≤ amax) :
    0 < K m amax 1 ∧ 0 < m*K m amin 0 := by
  have hm0 : 0 < m := by linarith
  exact ⟨K_pos m amax 1 hm (hmin.trans_le hA) zero_le_one,
    mul_pos hm0 (K_pos m amin 0 hm hmin zero_le_rfl)⟩

end Manuscript15.ReducedScalarNormEquivalence20261201

#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.K_antitone
#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.K_bounds
#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.R_upper
#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.V_bounds
#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.density_equiv
#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.integrated_equiv
#print axioms Manuscript15.ReducedScalarNormEquivalence20261201.equivalence_constants_positive
