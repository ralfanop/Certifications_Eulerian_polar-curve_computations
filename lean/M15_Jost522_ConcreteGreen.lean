import M15_Jost522_TailFactors
import M15_Jost522_NuclearAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real-frequency outgoing kernel on L² of a finite measure with finite
first moment. The two triangular factors are actual Hilbert--Schmidt maps. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*((|x|:ℝ):ℂ))

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

def tailPair (positive : Bool) (x y : ℝ) : ℂ :=
  ∫ s, tailFactor positive x s * tailFactor positive y s

theorem tailPair_eq (positive : Bool) (x y : ℝ) :
    tailPair positive x y =
    if side positive x ∧ side positive y then
      phase x * phase y * (∫ s : ℝ in (0:ℝ)..(min |x| |y|),
        1 / Complex.exp (2*Complex.I*(s:ℂ)))
    else 0 := by
  by_cases hx : side positive x <;> by_cases hy : side positive y
  · simp only [hx,hy,and_self,if_true]
    unfold tailPair
    have hf : (fun s => tailFactor positive x s * tailFactor positive y s) =
        (Ioo 0 (min |x| |y|)).indicator
          (fun s => phase x * phase y * (1/Complex.exp (2*Complex.I*(s:ℂ)))) := by
      funext s
      by_cases hxs : s ∈ Ioo 0 |x| <;> by_cases hys : s ∈ Ioo 0 |y|
      · have hm : s ∈ Ioo 0 (min |x| |y|) := ⟨hxs.1,lt_min hxs.2 hys.2⟩
        simp only [tailFactor,hx,hy,hxs,hys,and_self,if_true,indicator_of_mem hm,
          phase,one_div,← Complex.exp_neg,← Complex.exp_add]
        congr 1
        push_cast
        ring
      · have hm : s ∉ Ioo 0 (min |x| |y|) := fun h => hys ⟨h.1,lt_of_lt_of_le h.2 (min_le_right _ _)⟩
        simp [tailFactor,hx,hy,hxs,hys,hm]
      · have hm : s ∉ Ioo 0 (min |x| |y|) := fun h => hxs ⟨h.1,lt_of_lt_of_le h.2 (min_le_left _ _)⟩
        simp [tailFactor,hx,hy,hxs,hys,hm]
      · have hm : s ∉ Ioo 0 (min |x| |y|) := fun h => hxs ⟨h.1,lt_of_lt_of_le h.2 (min_le_left _ _)⟩
        simp [tailFactor,hx,hy,hxs,hys,hm]
    rw [hf,integral_indicator measurableSet_Ioo,integral_const_mul,
      intervalIntegral.integral_of_le (le_min (abs_nonneg x) (abs_nonneg y)),
      integral_Ioc_eq_integral_Ioo]
  · simp [tailPair,tailFactor,hx,hy]
  · simp [tailPair,tailFactor,hx,hy]
  · simp [tailPair,tailFactor,hx,hy]

theorem free_factor_algebra (e j : ℂ) :
    Complex.I/2 * (e*(1-2*Complex.I*j)) =
      Complex.I/2 * e + e*j := by
  linear_combination (-e*j) * Complex.I_mul_I

theorem green_tail_decomposition (x y : ℝ) :
    freeGreen x y = (Complex.I/2)*phase x*phase y +
      tailPair true x y + tailPair false x y := by
  rw [tailPair_eq,tailPair_eq]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp [side,hx,hy,not_lt.mpr hx,not_lt.mpr hy, phase,
      abs_of_nonneg hx,abs_of_nonneg hy, freeGreen,waveKernel,
      outgoing_same_half_factorisation x y, mul_assoc, ← Complex.exp_add,
      ← mul_add, ← Complex.ofReal_add, free_factor_algebra]
    rw [← mul_assoc 2 Complex.I]
    exact free_factor_algebra _ _
  · have hy' := lt_of_not_ge hy
    simp [side,hx,hy,hy',not_lt.mpr hx, phase,
      freeGreen,waveKernel,abs_of_nonneg hx,abs_of_nonpos hy'.le,
      abs_of_nonneg (sub_nonneg.mpr (le_trans hy'.le hx)),mul_assoc,← Complex.exp_add]
    congr 2
    ring
  · have hx' := lt_of_not_ge hx
    simp [side,hx,hy,hx',not_lt.mpr hy, phase,
      freeGreen,waveKernel,abs_of_nonpos hx'.le,abs_of_nonneg hy,
      abs_of_nonpos (sub_nonpos.mpr (le_trans hx'.le hy)),mul_assoc,← Complex.exp_add]
    congr 2
    ring
  · have hx' := lt_of_not_ge hx
    have hy' := lt_of_not_ge hy
    have h := outgoing_same_half_factorisation (-x) (-y)
    have hab : |-x - -y| = |x-y| := by rw [show -x - -y = -(x-y) by ring, abs_neg]
    rw [hab] at h
    simp [side,hx,hy,hx',hy', phase, freeGreen,waveKernel,h,
      abs_of_nonpos hx'.le,abs_of_nonpos hy'.le,mul_assoc,← Complex.exp_add,
      ← mul_add, ← Complex.ofReal_add, free_factor_algebra]
    rw [← mul_assoc 2 Complex.I]
    rw [show Complex.I * ((-x + -y : ℝ):ℂ) = -(Complex.I*(x:ℂ)) + -(Complex.I*(y:ℂ)) by push_cast; ring]
    exact free_factor_algebra _ _

variable (ν : Measure ℝ) [IsFiniteMeasure ν] (hm : Integrable (fun x : ℝ => |x|) ν)

def tailOp (positive : Bool) : Ltwo ν →L[ℂ] Ltwo ν :=
  (tailKernel positive ν hm).operator.comp (conjTailKernel positive ν hm).operator.adjoint

theorem tailOp_nuclear (positive : Bool) [Nontrivial (Ltwo ν)] :
    ∃ P : NuclearPresentation (Ltwo ν), P.operator = tailOp ν hm positive := by
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  exact hs_adjoint_product_nuclear b _ _ (tail_kernel_hs positive ν hm b).1
    (tail_kernel_hs positive ν hm b).2

theorem tailOp_ae (positive : Bool) (f : Ltwo ν) :
    (fun x => tailOp ν hm positive f x) =ᵐ[ν] fun x => ∫ y, tailPair positive x y * f y ∂ν := by
  let A := tailKernel positive ν hm
  let C := conjTailKernel positive ν hm
  have he := A.operator_raw_ae (C.operator.adjoint f)
  filter_upwards [he] with x hx
  change tailOp ν hm positive f x = A.raw (C.operator.adjoint f) x at hx
  rw [hx,L2Kernel.raw,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [C.operator_ae (A.row x)] with y hy
  rw [RCLike.inner_apply,hy]
  have hrow : (fun s => A.row x s) =ᵐ[volume] fun s => conj (tailFactor positive x s) :=
    (A.row_mem x).coeFn_toLp
  have hC : (fun s => C.k y s) = fun s => conj (tailFactor positive y s) := rfl
  have hi : (∫ s, conj (tailFactor positive y s) * A.row x s) =
      ∫ s, conj (tailFactor positive y s) * conj (tailFactor positive x s) := by
    apply integral_congr_ae
    filter_upwards [hrow] with s hs
    rw [hs]
  change f y * conj (∫ s, conj (tailFactor positive y s) * A.row x s) = _
  rw [hi,← integral_conj]
  simp only [map_mul,Complex.conj_conj,tailPair]
  rw [mul_comm (f y)]
  congr 1
  simp_rw [mul_comm (tailFactor positive y _)]

theorem phase_meas : StronglyMeasurable phase := by
  unfold phase
  exact Continuous.stronglyMeasurable (by fun_prop)

def phaseVec : Ltwo ν :=
  (MemLp.of_bound phase_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [phase_norm])).toLp phase

def conjPhaseVec : Ltwo ν :=
  (MemLp.of_bound (Complex.continuous_conj.comp_stronglyMeasurable phase_meas).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Complex.norm_conj,phase_norm])).toLp (fun x => conj (phase x))

def phaseRank : Ltwo ν →L[ℂ] Ltwo ν :=
  (innerSL ℂ (conjPhaseVec ν)).smulRight ((Complex.I/2) • phaseVec ν)

theorem phaseRank_ae (f : Ltwo ν) :
    (fun x => phaseRank ν f x) =ᵐ[ν] fun x => ∫ y, (Complex.I/2)*phase x*phase y*f y ∂ν := by
  have hphase : (fun x => phaseVec ν x) =ᵐ[ν] phase := MemLp.coeFn_toLp _
  have hcphase : (fun y => conjPhaseVec ν y) =ᵐ[ν] fun y => conj (phase y) := MemLp.coeFn_toLp _
  have h : ⟪conjPhaseVec ν, f⟫_ℂ = ∫ y, phase y * f y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcphase] with y hy
    simp [RCLike.inner_apply,hy,mul_comm]
  change (fun x => (⟪conjPhaseVec ν,f⟫_ℂ • ((Complex.I/2) • phaseVec ν)) x) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_smul (⟪conjPhaseVec ν,f⟫_ℂ) ((Complex.I/2) • phaseVec ν),
    Lp.coeFn_smul (Complex.I/2) (phaseVec ν), hphase] with x hx hx' hx''
  simp only [Pi.smul_apply,smul_eq_mul] at hx hx'
  rw [hx,hx',hx'',h,← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by ring

theorem tailPair_meas (positive : Bool) (x : ℝ) :
    StronglyMeasurable (tailPair positive x) := by
  unfold tailPair
  have h1 : StronglyMeasurable (fun q : ℝ × ℝ => tailFactor positive x q.2) :=
    (tailFactor_meas positive).comp_measurable (measurable_const.prodMk measurable_snd)
  exact (h1.mul (tailFactor_meas positive)).integral_prod_right'

theorem tailPair_le_one (positive : Bool) (x y : ℝ) :
    ‖tailPair positive x y‖ ≤ 1 := by
  rw [tailPair_eq]
  by_cases h : side positive x ∧ side positive y
  · rw [if_pos h,norm_mul,norm_mul,phase_norm,phase_norm,one_mul,one_mul]
    have hI : (-2*Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hInt : (∫ s : ℝ in (0:ℝ)..(min |x| |y|),1/Complex.exp (2*Complex.I*(s:ℂ))) =
        (Complex.exp ((-2*Complex.I)*(min |x| |y| : ℝ))-1)/(-2*Complex.I) := by
      simp only [one_div,← Complex.exp_neg,← neg_mul]
      rw [integral_exp_mul_complex hI]
      simp
    rw [hInt,norm_div,norm_mul,norm_neg,Complex.norm_I,mul_one]
    have hnorm : ‖Complex.exp ((-2*Complex.I)*(min |x| |y| : ℝ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hle := norm_sub_le (Complex.exp ((-2*Complex.I)*(min |x| |y|:ℝ))) (1:ℂ)
    rw [hnorm,norm_one] at hle
    norm_num at *
    linarith
  · simp [h]

theorem bounded_product_integrable (g : ℝ → ℂ) (hg : StronglyMeasurable g)
    (c : ℝ) (hc : ∀ y, ‖g y‖ ≤ c) (f : Ltwo ν) :
    Integrable (fun y => g y * f y) ν :=
  (MemLp.of_bound (p := 2) hg.aestronglyMeasurable c (ae_of_all _ hc)).integrable_mul
    (Lp.memLp f)

def outgoingGreen : Ltwo ν →L[ℂ] Ltwo ν :=
  phaseRank ν + tailOp ν hm true + tailOp ν hm false

theorem outgoingGreen_nuclear [Nontrivial (Ltwo ν)] :
    ∃ P : NuclearPresentation (Ltwo ν), P.operator = outgoingGreen ν hm := by
  obtain ⟨P,hP⟩ := rankOne_nuclear ((Complex.I/2) • phaseVec ν) (innerSL ℂ (conjPhaseVec ν))
  obtain ⟨Q,hQ⟩ := tailOp_nuclear ν hm true
  obtain ⟨R,hR⟩ := tailOp_nuclear ν hm false
  obtain ⟨S,hS⟩ := nuclear_add P Q
  obtain ⟨T,hT⟩ := nuclear_add S R
  exact ⟨T,by rw [hT,hS,hP,hQ,hR]; rfl⟩

theorem outgoingGreen_ae (f : Ltwo ν) :
    (fun x => outgoingGreen ν hm f x) =ᵐ[ν] fun x => ∫ y, freeGreen x y * f y ∂ν := by
  let a := phaseRank ν f
  let b := tailOp ν hm true f
  let c := tailOp ν hm false f
  have h : outgoingGreen ν hm f = a+b+c := rfl
  rw [h]
  filter_upwards [Lp.coeFn_add (a+b) c,Lp.coeFn_add a b,phaseRank_ae ν f,
    tailOp_ae ν hm true f,tailOp_ae ν hm false f] with x habc hab ha hb hc
  simp only [Pi.add_apply] at habc hab
  change a x = _ at ha
  change b x = _ at hb
  change c x = _ at hc
  rw [habc,hab,ha,hb,hc]
  have h1 : Integrable (fun y => (Complex.I/2)*phase x*phase y*f y) ν := by
    apply bounded_product_integrable ν _ (phase_meas.const_mul _) (1/2) (fun y => ?_) f
    rw [norm_mul,norm_mul,phase_norm,phase_norm,norm_div,Complex.norm_I]
    norm_num
  have h2 := bounded_product_integrable ν _ (tailPair_meas true x) 1 (tailPair_le_one true x) f
  have h3 := bounded_product_integrable ν _ (tailPair_meas false x) 1 (tailPair_le_one false x) f
  rw [← integral_add h1 h2]
  have hadd := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (Complex.I/2)*phase x*phase y*f y + tailPair true x y*f y + tailPair false x y*f y = freeGreen x y*f y
    rw [green_tail_decomposition]
    ring

end M15.Jost522.Fredholm
