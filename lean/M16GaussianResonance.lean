import Manuscript16.DiracMaxwellCoefficientModel20261124

/-! M16 §12.3 (227–231). The two temporal signs of the resonant
spectrum are included in the index. This is the actual coefficient-space
source condition and cutoff inverse; geometric mode completeness is an
external classical input, not re-proved here. -/
noncomputable section
open scoped ENNReal
open Manuscript16.V166L2SpectralInverse Manuscript16.DiracMaxwellCoefficientModel20261124
namespace M16GaussianResonance

def ResonantIndex := Σ n : ℕ, Bool × Fin (2*((n+2)^2-1))

def gaussian (t : ℝ) (n : ℕ) : ℝ := Real.exp (-t*((n:ℝ)+2)^2)

def resonantMultiplier (t λ : ℝ) (j : ResonantIndex) : ℝ := λ*gaussian t j.1

def gain (t λ : ℝ) (n : ℕ) : ℝ := Real.exp (t*((n:ℝ)+2)^2)/λ

def cutoffGain (t λ : ℝ) (N : ℕ) (j : ResonantIndex) : ℂ :=
  if j.1 ≤ N then (gain t λ j.1 : ℂ) else 0

def shiftedEigen (t λ : ℝ) (i : MaxwellIndex) : ℝ :=
  maxwellEigen i + λ*gaussian t i.1

theorem gaussian_pos (t : ℝ) (n : ℕ) : 0 < gaussian t n := by
  exact Real.exp_pos _

theorem gaussian_le_one (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : gaussian t n ≤ 1 := by
  unfold gaussian
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sq_nonneg ((n:ℝ)+2))])

theorem gaussian_lt_one (t : ℝ) (ht : 0 < t) (n : ℕ) : gaussian t n < 1 := by
  unfold gaussian
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos ht (show 0 < ((n:ℝ)+2)^2 by positivity)])

theorem gaussian_antitone (t : ℝ) (ht : 0 ≤ t) (n m : ℕ) (h : n ≤ m) : gaussian t m ≤ gaussian t n := by
  unfold gaussian
  apply Real.exp_le_exp.mpr
  have h' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  have hs : ((n:ℝ)+2)^2 ≤ ((m:ℝ)+2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (n:ℝ)+(m:ℝ)+4 by positivity)]
  simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hs ht)

theorem gaussian_strict_antitone (t : ℝ) (ht : 0 < t) (n m : ℕ) (h : n < m) : gaussian t m < gaussian t n := by
  unfold gaussian
  apply Real.exp_lt_exp.mpr
  have h' : (n:ℝ) < (m:ℝ) := by exact_mod_cast h
  have hs : ((n:ℝ)+2)^2 < ((m:ℝ)+2)^2 := by
    nlinarith [mul_pos (sub_pos.mpr h') (show 0 < (n:ℝ)+(m:ℝ)+4 by positivity)]
  simpa only [neg_mul] using neg_lt_neg (mul_lt_mul_of_pos_left hs ht)

theorem gaussian_semigroup (t u : ℝ) (n : ℕ) : gaussian (t+u) n = gaussian t n * gaussian u n := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  ring

theorem gaussian_inverse (t : ℝ) (n : ℕ) : (gaussian t n)⁻¹ = Real.exp (t*((n:ℝ)+2)^2) := by
  unfold gaussian
  rw [neg_mul,Real.exp_neg,inv_inv]

theorem resonant_multiplier_positive (t λ : ℝ) (hλ : 0 < λ) (j : ResonantIndex) : 0 < resonantMultiplier t λ j := by
  exact mul_pos hλ (gaussian_pos t j.1)

theorem resonant_multiplier_bound (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (j : ResonantIndex) : ‖(resonantMultiplier t λ j : ℂ)‖ ≤ λ := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hλ (gaussian_pos t j.1).le)]
  unfold resonantMultiplier
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (gaussian_le_one t ht j.1) hλ

def resonantOperator (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) :
    L2 ResonantIndex →L[ℂ] L2 ResonantIndex :=
  diagonal (fun j => (resonantMultiplier t λ j : ℂ)) λ hλ (resonant_multiplier_bound t λ ht hλ)

theorem gain_pos (t λ : ℝ) (hλ : 0 < λ) (n : ℕ) : 0 < gain t λ n := by
  exact div_pos (Real.exp_pos _) hλ

theorem resonant_inverse_product (t λ : ℝ) (hλ : 0 < λ) (j : ResonantIndex) : resonantMultiplier t λ j * gain t λ j.1 = 1 := by
  have he : gaussian t j.1 * Real.exp (t*((j.1:ℝ)+2)^2) = 1 := by
    unfold gaussian
    rw [← Real.exp_add,show -t*((j.1:ℝ)+2)^2+t*((j.1:ℝ)+2)^2=0 by ring,Real.exp_zero]
  unfold resonantMultiplier gain
  calc
    λ * gaussian t j.1 * (Real.exp (t*((j.1:ℝ)+2)^2) / λ) =
        (λ * (gaussian t j.1 * Real.exp (t*((j.1:ℝ)+2)^2))) / λ := by ring
    _ = 1 := by rw [he,mul_one,div_self hλ.ne']

theorem gain_eq_inv (t λ : ℝ) (hλ : 0 < λ) (j : ResonantIndex) : gain t λ j.1 = (resonantMultiplier t λ j)⁻¹ := by
  have h := resonant_inverse_product t λ hλ j
  have hp := (resonant_multiplier_positive t λ hλ j).ne'
  apply (mul_left_cancel₀ hp)
  rw [h,mul_inv_cancel₀ hp]

theorem gain_monotone (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (n m : ℕ) (h : n ≤ m) : gain t λ n ≤ gain t λ m := by
  unfold gain
  apply div_le_div_of_nonneg_right _ hλ.le
  apply Real.exp_le_exp.mpr
  have h' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  have hs : ((n:ℝ)+2)^2 ≤ ((m:ℝ)+2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (n:ℝ)+(m:ℝ)+4 by positivity)]
  exact mul_le_mul_of_nonneg_left hs ht

theorem resonant_inverse_product_complex (t λ : ℝ) (hλ : 0 < λ) (j : ResonantIndex) : (resonantMultiplier t λ j : ℂ) * (gain t λ j.1 : ℂ) = 1 := by
  rw [← Complex.ofReal_mul,resonant_inverse_product t λ hλ j,Complex.ofReal_one]

theorem resonant_operator_injective (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) : Function.Injective (resonantOperator t λ ht hλ.le) := by
  intro x y h
  apply lp.ext
  funext j
  have hj := congrArg (fun v : L2 ResonantIndex => v j) h
  change (resonantMultiplier t λ j : ℂ)*x j = (resonantMultiplier t λ j : ℂ)*y j at hj
  have hn : (resonantMultiplier t λ j : ℂ) ≠ 0 := by
    exact_mod_cast (resonant_multiplier_positive t λ hλ j).ne'
  exact mul_left_cancel₀ hn hj

theorem resonant_solution_coeff (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (x f : L2 ResonantIndex) (h : resonantOperator t λ ht hλ.le x = f) (j : ResonantIndex) : x j = (gain t λ j.1 : ℂ)*f j := by
  have hj := congrArg (fun v : L2 ResonantIndex => v j) h
  change (resonantMultiplier t λ j : ℂ)*x j = f j at hj
  calc
    x j = (gain t λ j.1 : ℂ)*((resonantMultiplier t λ j : ℂ)*x j) := by
      rw [← mul_assoc,mul_comm (gain t λ j.1 : ℂ),resonant_inverse_product_complex t λ hλ j,one_mul]
    _ = _ := by rw [hj]

theorem resonant_source_iff (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (f : L2 ResonantIndex) : (∃ x : L2 ResonantIndex, resonantOperator t λ ht hλ.le x = f) ↔ Memℓp (fun j => (gain t λ j.1 : ℂ)*f j) 2 := by
  constructor
  · rintro ⟨x,hx⟩
    rw [show (fun j => (gain t λ j.1 : ℂ)*f j) = (x : ResonantIndex → ℂ) by
      funext j; exact (resonant_solution_coeff t λ ht hλ x f hx j).symm]
    exact lp.memℓp x
  · intro hf
    let x : L2 ResonantIndex := ⟨_,hf⟩
    refine ⟨x,?_⟩
    apply lp.ext
    funext j
    change (resonantMultiplier t λ j : ℂ)*((gain t λ j.1 : ℂ)*f j) = f j
    rw [← mul_assoc,resonant_inverse_product_complex t λ hλ j,one_mul]

theorem source_weight_independent_lambda (t λ : ℝ) (hλ : 0 < λ) (f : L2 ResonantIndex) : Memℓp (fun j => (gain t λ j.1 : ℂ)*f j) 2 ↔ Memℓp (fun j => (Real.exp (t*((j.1:ℝ)+2)^2) : ℂ)*f j) 2 := by
  constructor
  · intro h
    have he : (fun j => (Real.exp (t*((j.1:ℝ)+2)^2) : ℂ)*f j) =
        (λ:ℂ) • (fun j => (gain t λ j.1 : ℂ)*f j) := by
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,gain,Complex.ofReal_div]
      field_simp [show (λ:ℂ) ≠ 0 by exact_mod_cast hλ.ne']
      <;> ring
    rw [he]
    exact h.const_smul _
  · intro h
    have he : (fun j => (gain t λ j.1 : ℂ)*f j) =
        (λ:ℂ)⁻¹ • (fun j => (Real.exp (t*((j.1:ℝ)+2)^2) : ℂ)*f j) := by
      funext j
      simp only [Pi.smul_apply,smul_eq_mul,gain,Complex.ofReal_div,div_eq_mul_inv]
      ring
    rw [he]
    exact h.const_smul _

theorem gaussian_source_criterion (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (f : L2 ResonantIndex) : (∃ x : L2 ResonantIndex, resonantOperator t λ ht hλ.le x = f) ↔ Memℓp (fun j => (Real.exp (t*((j.1:ℝ)+2)^2) : ℂ)*f j) 2 := by
  exact (resonant_source_iff t λ ht hλ f).trans (source_weight_independent_lambda t λ hλ f)

theorem gaussian_source_unique (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (f : L2 ResonantIndex) (hf : Memℓp (fun j => (Real.exp (t*((j.1:ℝ)+2)^2) : ℂ)*f j) 2) : ∃! x : L2 ResonantIndex, resonantOperator t λ ht hλ.le x = f := by
  obtain ⟨x,hx⟩ := (gaussian_source_criterion t λ ht hλ f).2 hf
  refine ⟨x,hx,?_⟩
  intro y hy
  exact resonant_operator_injective t λ ht hλ (hy.trans hx.symm)

theorem cutoff_gain_bound (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (N : ℕ) (j : ResonantIndex) : ‖cutoffGain t λ N j‖ ≤ gain t λ N := by
  unfold cutoffGain
  split_ifs with h
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gain_pos t λ hλ j.1)]
    exact gain_monotone t λ ht hλ j.1 N h
  · rw [norm_zero]
    exact (gain_pos t λ hλ N).le

def cutoffInverse (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (N : ℕ) :
    L2 ResonantIndex →L[ℂ] L2 ResonantIndex :=
  diagonal (cutoffGain t λ N) (gain t λ N) (gain_pos t λ hλ N).le
    (cutoff_gain_bound t λ ht hλ N)

theorem cutoff_gain_norm_exact (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (N : ℕ) : ‖cutoffInverse t λ ht hλ N‖ = gain t λ N := by
  apply le_antisymm
  · exact diagonal_norm_le _ _ _ _
  · let j : ResonantIndex := ⟨N,true,⟨0,by
        have h : 2 ≤ N+2 := by omega
        have hh : 4 ≤ (N+2)^2 := by nlinarith [Nat.zero_le N, Nat.zero_le (N*N)]
        omega⟩⟩
    have h := diagonal_norm_ge_entry (cutoffGain t λ N) (gain t λ N) (gain_pos t λ hλ N).le (cutoff_gain_bound t λ ht hλ N) j
    change ‖cutoffGain t λ N j‖ ≤ ‖cutoffInverse t λ ht hλ N‖ at h
    simpa only [cutoffGain,j,if_pos (le_refl N),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gain_pos t λ hλ N)] using h

theorem cutoff_inverse_coeff (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (N : ℕ) (f : L2 ResonantIndex) (j : ResonantIndex) : resonantOperator t λ ht hλ.le (cutoffInverse t λ ht hλ N f) j = if j.1 ≤ N then f j else 0 := by
  change (resonantMultiplier t λ j : ℂ)*(cutoffGain t λ N j*f j) = _
  unfold cutoffGain
  split_ifs
  · rw [← mul_assoc,resonant_inverse_product_complex t λ hλ j,one_mul]
  · simp

theorem cutoff_inverse_supported (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 < λ) (N : ℕ) (f : L2 ResonantIndex) (hf : ∀ j : ResonantIndex, N < j.1 → f j = 0) : resonantOperator t λ ht hλ.le (cutoffInverse t λ ht hλ N f) = f := by
  apply lp.ext
  funext j
  rw [cutoff_inverse_coeff]
  split_ifs with h
  · rfl
  · exact (hf j (lt_of_not_ge h)).symm

theorem maxwell_gap_from_inverse (i : MaxwellIndex) : 4 ≤ |maxwellEigen i| := by
  have hp : 0 < |maxwellEigen i| := abs_pos.mpr (maxwellEigen_ne_zero i)
  have h := maxwellWeight_bound i
  rw [maxwellWeight_eq_inv,abs_inv,← one_div] at h
  have hh := (div_le_iff₀ hp).mp h
  linarith

theorem nonresonant_shift_bound (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (i : MaxwellIndex) : |λ*gaussian t i.1| ≤ λ := by
  rw [abs_of_nonneg (mul_nonneg hλ (gaussian_pos t i.1).le)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (gaussian_le_one t ht i.1) hλ

theorem nonresonant_shifted_gap (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (i : MaxwellIndex) : 4-λ ≤ |shiftedEigen t λ i| := by
  have h := abs_add_le (maxwellEigen i + λ*gaussian t i.1) (-(λ*gaussian t i.1))
  rw [show maxwellEigen i + λ*gaussian t i.1 + -(λ*gaussian t i.1) = maxwellEigen i by ring,abs_neg] at h
  unfold shiftedEigen
  linarith [maxwell_gap_from_inverse i,nonresonant_shift_bound t λ ht hλ i]

theorem nonresonant_inverse_bound (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (h4 : λ < 4) (i : MaxwellIndex) : ‖(((shiftedEigen t λ i)⁻¹ : ℝ) : ℂ)‖ ≤ (4-λ)⁻¹ := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_inv,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by linarith) (nonresonant_shifted_gap t λ ht hλ i)

def nonresonantInverse (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (h4 : λ < 4) :
    L2 MaxwellIndex →L[ℂ] L2 MaxwellIndex :=
  diagonal (fun i => (((shiftedEigen t λ i)⁻¹ : ℝ) : ℂ)) (4-λ)⁻¹ (inv_nonneg.mpr (sub_nonneg.mpr h4.le))
    (nonresonant_inverse_bound t λ ht hλ h4)

theorem nonresonant_inverse_norm_bound (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (h4 : λ < 4) : ‖nonresonantInverse t λ ht hλ h4‖ ≤ (4-λ)⁻¹ := by
  exact diagonal_norm_le _ _ _ _

theorem nonresonant_inverse_graph (t λ : ℝ) (ht : 0 ≤ t) (hλ : 0 ≤ λ) (h4 : λ < 4) (f : L2 MaxwellIndex) : (nonresonantInverse t λ ht hλ h4 f,f) ∈ (multOp (fun i : MaxwellIndex => (shiftedEigen t λ i : ℂ))).graph := by
  apply (mem_graph_multOp_iff _ _).2
  intro i
  have hp : 0 < |shiftedEigen t λ i| := lt_of_lt_of_le (by linarith) (nonresonant_shifted_gap t λ ht hλ i)
  have hn : shiftedEigen t λ i ≠ 0 := abs_pos.mp hp
  change f i = (shiftedEigen t λ i : ℂ)*((((shiftedEigen t λ i)⁻¹ : ℝ) : ℂ)*f i)
  rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hn,Complex.ofReal_one,one_mul]

#print axioms gaussian_pos
#print axioms gaussian_le_one
#print axioms gaussian_lt_one
#print axioms gaussian_antitone
#print axioms gaussian_strict_antitone
#print axioms gaussian_semigroup
#print axioms gaussian_inverse
#print axioms resonant_multiplier_positive
#print axioms resonant_multiplier_bound
#print axioms gain_pos
#print axioms resonant_inverse_product
#print axioms gain_eq_inv
#print axioms gain_monotone
#print axioms resonant_inverse_product_complex
#print axioms resonant_operator_injective
#print axioms resonant_solution_coeff
#print axioms resonant_source_iff
#print axioms source_weight_independent_lambda
#print axioms gaussian_source_criterion
#print axioms gaussian_source_unique
#print axioms cutoff_gain_bound
#print axioms cutoff_gain_norm_exact
#print axioms cutoff_inverse_coeff
#print axioms cutoff_inverse_supported
#print axioms maxwell_gap_from_inverse
#print axioms nonresonant_shift_bound
#print axioms nonresonant_shifted_gap
#print axioms nonresonant_inverse_bound
#print axioms nonresonant_inverse_norm_bound
#print axioms nonresonant_inverse_graph
end M16GaussianResonance
