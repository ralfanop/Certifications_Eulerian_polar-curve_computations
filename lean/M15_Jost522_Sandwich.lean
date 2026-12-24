import M15_Jost522_WeightedOperator

/-! The smallness condition acts on the genuine integral kernel,
not on the possibly much larger norm of the unsymmetrised operator. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

variable (ν : Measure ℝ) [IsFiniteMeasure ν]
variable (m : ℝ → ℝ) (hm : StronglyMeasurable m)
  (h0 : ∀ x, 0 ≤ m x) (h1 : ∀ x, m x ≤ 1)

def rootWeight (x : ℝ) : ℂ := (Real.sqrt (m x) : ℂ)

include hm in
include hm in
theorem rootWeight_meas : StronglyMeasurable (rootWeight m) :=
  Complex.continuous_ofReal.comp_stronglyMeasurable (Real.continuous_sqrt.comp_stronglyMeasurable hm)

include h1 in
theorem rootWeight_norm (x : ℝ) : ‖rootWeight m x‖ ≤ 1 := by
  rw [rootWeight,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (h1 x)).trans_eq Real.sqrt_one

include h0 in
theorem rootWeight_sq (x : ℝ) : ‖rootWeight m x‖^2 = m x := by
  rw [rootWeight,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (h0 x)]

include hm h0 h1 in
include hm h0 h1 in
theorem m_integrable : Integrable m ν :=
  (MemLp.of_bound (p := 1) hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)).integrable (by norm_num)

def symGreen (x y : ℝ) : ℂ := rootWeight m x * freeGreen x y * rootWeight m y

include hm in
include hm in
theorem symGreen_meas : StronglyMeasurable (fun xy : ℝ × ℝ => symGreen m xy.1 xy.2) := by
  have hg : Continuous (fun xy : ℝ × ℝ => freeGreen xy.1 xy.2) := by
    unfold freeGreen waveKernel
    fun_prop
  exact (((rootWeight_meas m hm).comp_measurable measurable_fst).mul hg.stronglyMeasurable).mul
    ((rootWeight_meas m hm).comp_measurable measurable_snd)

include h0 in
theorem symGreen_sq (x y : ℝ) : ‖symGreen m x y‖^2 = m x*m y/4 := by
  rw [symGreen,norm_mul,norm_mul,mul_pow,mul_pow,freeGreen_abs,rootWeight_sq m h0,rootWeight_sq m h0]
  ring

include hm h0 h1 in
theorem symGreen_row_integrable (x : ℝ) : Integrable (fun y => ‖symGreen m x y‖^2) ν := by
  simp_rw [symGreen_sq m h0]
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
    (m_integrable ν m hm h0 h1).const_mul (m x/4)

include h0 in
theorem symGreen_row_mass (x : ℝ) :
    (∫ y, ‖symGreen m x y‖^2 ∂ν) = m x*(∫ y, m y ∂ν)/4 := by
  simp_rw [symGreen_sq m h0,div_eq_mul_inv]
  rw [integral_mul_const,integral_const_mul]

include hm h0 h1 in
include hm h0 h1 in
theorem symGreen_mass_integrable :
    Integrable (fun x => ∫ y, ‖symGreen m x y‖^2 ∂ν) ν := by
  simp_rw [symGreen_row_mass ν m h0]
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
    (m_integrable ν m hm h0 h1).const_mul ((∫ y, m y ∂ν)/4)

def symKernel : L2Kernel ν ν :=
  L2Kernel.ofSquareIntegral (symGreen m) (symGreen_meas m hm)
    (symGreen_row_integrable ν m hm h0 h1) (symGreen_mass_integrable ν m hm h0 h1)

theorem symKernel_row_mass (x : ℝ) :
    ‖(symKernel ν m hm h0 h1).row x‖^2 = m x*(∫ y, m y ∂ν)/4 := by
  rw [L2Kernel.row,row_norm_sq]
  simp only [Complex.norm_conj]
  exact symGreen_row_mass ν m h0 x

theorem symKernel_norm_bound :
    ‖(symKernel ν m hm h0 h1).operator‖ ≤ (∫ y, m y ∂ν)/2 := by
  let K := symKernel ν m hm h0 h1
  let a := ∫ y, m y ∂ν
  have ha : 0 ≤ a := integral_nonneg h0
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith : 0 ≤ a/2)
  intro f
  have hrow : Integrable (fun x => ‖K.row x‖^2) ν := by
    change Integrable (fun x => ‖K.row x‖^2) ν
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      K.mass_mem.integrable_norm_pow (p := 2) (by decide)
  have hsq : ‖K.operator f‖^2 ≤ (a/2*‖f‖)^2 := by
    rw [ltwo_norm_sq]
    calc
      _ ≤ ∫ x, ‖K.row x‖^2*‖f‖^2 ∂ν := by
        apply integral_mono_ae ((Lp.memLp (K.operator f)).integrable_norm_pow (p := 2) (by decide))
          (hrow.mul_const _)
        filter_upwards [K.operator_raw_ae f] with x hx
        rw [hx,← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (K.raw_bound f x) 2
      _ = _ := by
        rw [integral_mul_const]
        simp_rw [show ∀ x, ‖K.row x‖^2 = m x*a/4 from symKernel_row_mass ν m hm h0 h1]
        simp_rw [div_eq_mul_inv]
        rw [integral_mul_const,integral_mul_const]
        change a*a*4⁻¹*‖f‖^2 = _
        ring
  exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (norm_nonneg _))

variable (hmom : Integrable (fun x : ℝ => |x|) ν)

theorem symKernel_eq :
    (symKernel ν m hm h0 h1).operator =
      (weightedMul (rootWeight m) (rootWeight_meas m hm) 1 (rootWeight_norm m h1)).comp
        ((outgoingGreen ν hmom).comp
          (weightedMul (rootWeight m) (rootWeight_meas m hm) 1 (rootWeight_norm m h1))) := by
  let S : Ltwo ν →L[ℂ] Ltwo ν := weightedMul (rootWeight m) (rootWeight_meas m hm) 1 (rootWeight_norm m h1)
  let G := outgoingGreen ν hmom
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(symKernel ν m hm h0 h1).operator_ae f,
    weightedMul_ae (rootWeight m) (rootWeight_meas m hm) 1 (rootWeight_norm m h1) (G (S f)),
    outgoingGreen_ae ν hmom (S f)] with x hx hS hG
  change _ = S (G (S f)) x
  change S (G (S f)) x = _ at hS
  change G (S f) x = _ at hG
  rw [hx,hS,hG,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weightedMul_ae (rootWeight m) (rootWeight_meas m hm) 1 (rootWeight_norm m h1) f]
    with y hy
  change S f y = _ at hy
  rw [hy]
  change symGreen m x y * f y = _
  unfold symGreen
  ring

def realWeight (x : ℝ) : ℂ := m x

include hm in
include hm in
theorem realWeight_meas : StronglyMeasurable (realWeight m) :=
  Complex.continuous_ofReal.comp_stronglyMeasurable hm

include h0 h1 in
theorem realWeight_bound (x : ℝ) : ‖realWeight m x‖ ≤ 1 := by
  rw [realWeight,Complex.norm_real,Real.norm_of_nonneg (h0 x)]
  exact h1 x

include h0 in
theorem rootWeight_product (x : ℝ) : rootWeight m x*rootWeight m x = realWeight m x := by
  rw [rootWeight,realWeight,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (h0 x)]

theorem actual_outgoing_inverse (hsmall : (∫ x, m x ∂ν) < 2) :
    ∃ Q : Ltwo ν →L[ℂ] Ltwo ν,
      (1+(outgoingGreen ν hmom)*(weightedMul (realWeight m) (realWeight_meas m hm) 1
        (realWeight_bound m h0 h1)))*Q = 1 ∧
      Q*(1+(outgoingGreen ν hmom)*(weightedMul (realWeight m) (realWeight_meas m hm) 1
        (realWeight_bound m h0 h1))) = 1 := by
  let S : Ltwo ν →L[ℂ] Ltwo ν := weightedMul (rootWeight m) (rootWeight_meas m hm) 1 (rootWeight_norm m h1)
  let G := outgoingGreen ν hmom
  have hS : S*S = weightedMul (realWeight m) (realWeight_meas m hm) 1 (realWeight_bound m h0 h1) := by
    have e : (fun x => rootWeight m x*rootWeight m x) = realWeight m := funext (rootWeight_product m h0)
    have h := weightedMul_comp (ν := ν) (rootWeight m) (rootWeight m)
      (rootWeight_meas m hm) (rootWeight_meas m hm) 1 1 (rootWeight_norm m h1) (rootWeight_norm m h1)
      1 (fun x => by rw [rootWeight_product m h0]; exact realWeight_bound m h0 h1 x)
    change S*S = _ at h
    convert h using 1
    congr 1
    exact e.symm
  have hb : ‖S*(G*S)‖ < 1 := by
    have hh := symKernel_eq ν m hm h0 h1 hmom
    change (symKernel ν m hm h0 h1).operator = S*(G*S) at hh
    rw [← hh]
    exact (symKernel_norm_bound ν m hm h0 h1).trans_lt (by linarith)
  obtain ⟨Q,hQ,hQ'⟩ := norm_small_jacobson (G*S) S hb
  rw [mul_assoc,hS] at hQ hQ'
  exact ⟨Q,hQ,hQ'⟩

end M15.Jost522.Fredholm
