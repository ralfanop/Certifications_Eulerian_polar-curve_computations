import M15_V574E_TailFactors
import M15_V574E_PhysicalMinors

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate Interval
namespace M15.Jost522.Fredholm.ComplexWave
variable (k : UpperWave)

def phase (x : ℝ) : ℂ := Complex.exp ((Complex.I*k.q)*((|x|:ℝ):ℂ))

theorem phase_norm (x : ℝ) : ‖(phase k) x‖ ≤ 1 := by
  change ‖expPhase (Complex.I*k.q) |x|‖ ≤ 1
  rw [phase_norm_formula,← Real.exp_zero,Real.exp_le_exp]
  nlinarith [mul_nonneg k.im_nonneg (abs_nonneg x)]

def tailPair (positive : Bool) (x y : ℝ) : ℂ :=
  ∫ s, (tailFactor k) positive x s * (tailFactor k) positive y s

theorem tailPair_eq (positive : Bool) (x y : ℝ) :
    (tailPair k) positive x y =
    if side positive x ∧ side positive y then
      (phase k) x * (phase k) y * (∫ s : ℝ in (0:ℝ)..(min |x| |y|),
        1 / Complex.exp ((2*Complex.I*k.q)*(s:ℂ)))
    else 0 := by
  by_cases hx : side positive x <;> by_cases hy : side positive y
  · simp only [hx,hy,and_self,if_true]
    unfold tailPair
    have hf : (fun s => (tailFactor k) positive x s * (tailFactor k) positive y s) =
        (Ioo 0 (min |x| |y|)).indicator
          (fun s => (phase k) x * (phase k) y * (1/Complex.exp ((2*Complex.I*k.q)*(s:ℂ)))) := by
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

theorem tailPair_closed (positive : Bool) (x y : ℝ) (h : side positive x ∧ side positive y) :
    (tailPair k) positive x y = (Complex.I/(2*k.q))*((phase k) x*(phase k) y)*
      (Complex.exp ((-2*Complex.I*k.q)*(min |x| |y|:ℝ))-1) := by
  rw [tailPair_eq,if_pos h]
  have hn : (-2*Complex.I*k.q : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) k.nonzero
  have he : (∫ s : ℝ in (0:ℝ)..(min |x| |y|), 1/Complex.exp (2*Complex.I*k.q*(s:ℂ))) =
      (Complex.exp ((-2*Complex.I*k.q)*(min |x| |y|:ℝ))-1)/(-2*Complex.I*k.q) := by
    simp only [one_div,← Complex.exp_neg]
    have hh (s : ℝ) : -(2*Complex.I*k.q*(s:ℂ)) = (-2*Complex.I*k.q)*(s:ℂ) := by ring
    simp_rw [hh,integral_exp_mul_complex hn]
    simp
  rw [he]
  field_simp [hn,k.nonzero,Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem phase_product_shift (x y : ℝ) :
    (phase k) x*(phase k) y*Complex.exp ((-2*Complex.I*k.q)*(min |x| |y|:ℝ)) =
      Complex.exp (Complex.I*k.q*((|x|+|y|-2*min |x| |y|:ℝ):ℂ)) := by
  unfold phase
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem abs_same_side (x y : ℝ)
    (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    |x-y| = |x|+|y|-2*min |x| |y| := by
  rcases h with h | h <;> rcases h with ⟨hx,hy⟩
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy,abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · rw [min_eq_right (le_of_not_ge hxy),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))]; ring
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    by_cases hxy : x ≤ y
    · rw [min_eq_right (neg_le_neg hxy),abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · rw [min_eq_left (neg_le_neg (le_of_not_ge hxy)),abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))]; ring

theorem same_side_decomposition (positive : Bool) (x y : ℝ)
    (h : side positive x ∧ side positive y) :
    physicalGreen k x y = (Complex.I/(2*k.q))*(phase k) x*(phase k) y + (tailPair k) positive x y := by
  have ha : |x-y| = |x|+|y|-2*min |x| |y| := by
    apply abs_same_side
    cases positive
    · right; exact ⟨(show x < 0 from h.1).le,(show y < 0 from h.2).le⟩
    · left; exact h
  rw [physicalGreen_exact,ha,← phase_product_shift,(tailPair_closed k) positive x y h]
  ring

theorem green_tail_decomposition (x y : ℝ) :
    physicalGreen k x y = (Complex.I/(2*k.q))*(phase k) x*(phase k) y +
      (tailPair k) true x y + (tailPair k) false x y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have h : side true x ∧ side true y := ⟨hx,hy⟩
    rw [(same_side_decomposition k) true x y h,(tailPair_eq k) false x y]
    simp [side,not_lt.mpr hx,not_lt.mpr hy]
  · have hy' := lt_of_not_ge hy
    have ht : ¬ (side true x ∧ side true y) := by simp [side,hy]
    have hf : ¬ (side false x ∧ side false y) := by simp [side,not_lt.mpr hx]
    rw [tailPair_eq,if_neg ht,tailPair_eq,if_neg hf,add_zero,add_zero]
    rw [physicalGreen_exact,abs_of_nonneg (sub_nonneg.mpr (hy'.le.trans hx))]
    unfold phase
    rw [abs_of_nonneg hx,abs_of_nonpos hy'.le,mul_assoc (Complex.I/(2*k.q)) (Complex.exp _) (Complex.exp _),← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have hx' := lt_of_not_ge hx
    have ht : ¬ (side true x ∧ side true y) := by simp [side,hx]
    have hf : ¬ (side false x ∧ side false y) := by simp [side,not_lt.mpr hy]
    rw [tailPair_eq,if_neg ht,tailPair_eq,if_neg hf,add_zero,add_zero]
    rw [physicalGreen_exact,abs_of_nonpos (sub_nonpos.mpr (hx'.le.trans hy))]
    unfold phase
    rw [abs_of_nonpos hx'.le,abs_of_nonneg hy,mul_assoc (Complex.I/(2*k.q)) (Complex.exp _) (Complex.exp _),← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have h : side false x ∧ side false y := ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩
    rw [(same_side_decomposition k) false x y h,(tailPair_eq k) true x y]
    simp [side,hx,hy]

variable (ν : Measure ℝ) [IsFiniteMeasure ν] (hm : Integrable (fun x : ℝ => |x|) ν)

def tailOp (positive : Bool) : Ltwo ν →L[ℂ] Ltwo ν :=
  ((tailKernel k) positive ν hm).operator.comp ((conjTailKernel k) positive ν hm).operator.adjoint

theorem tailOp_nuclear (positive : Bool) [Nontrivial (Ltwo ν)] :
    ∃ P : NuclearPresentation (Ltwo ν), P.operator = (tailOp k) ν hm positive := by
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ (Ltwo (volume : Measure ℝ))
  exact hs_adjoint_product_nuclear b _ _ ((tail_kernel_hs k) positive ν hm b).1
    ((tail_kernel_hs k) positive ν hm b).2

theorem tailOp_ae (positive : Bool) (f : Ltwo ν) :
    (fun x => (tailOp k) ν hm positive f x) =ᵐ[ν] fun x => ∫ y, (tailPair k) positive x y * f y ∂ν := by
  let A := (tailKernel k) positive ν hm
  let C := (conjTailKernel k) positive ν hm
  have he := A.operator_raw_ae (C.operator.adjoint f)
  filter_upwards [he] with x hx
  change (tailOp k) ν hm positive f x = A.raw (C.operator.adjoint f) x at hx
  rw [hx,L2Kernel.raw,adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [C.operator_ae (A.row x)] with y hy
  rw [RCLike.inner_apply,hy]
  have hrow : (fun s => A.row x s) =ᵐ[volume] fun s => conj ((tailFactor k) positive x s) :=
    (A.row_mem x).coeFn_toLp
  have hC : (fun s => C.k y s) = fun s => conj ((tailFactor k) positive y s) := rfl
  have hi : (∫ s, conj ((tailFactor k) positive y s) * A.row x s) =
      ∫ s, conj ((tailFactor k) positive y s) * conj ((tailFactor k) positive x s) := by
    apply integral_congr_ae
    filter_upwards [hrow] with s hs
    rw [hs]
  change f y * conj (∫ s, conj ((tailFactor k) positive y s) * A.row x s) = _
  rw [hi,← integral_conj]
  simp only [map_mul,Complex.conj_conj,tailPair]
  rw [mul_comm (f y)]
  congr 1
  simp_rw [mul_comm ((tailFactor k) positive y _)]

theorem phase_meas : StronglyMeasurable (phase k) := by
  unfold phase
  exact Continuous.stronglyMeasurable (by fun_prop)

def phaseVec : Ltwo ν :=
  (MemLp.of_bound (phase_meas k).aestronglyMeasurable 1
    (ae_of_all _ fun x => (phase_norm k) x)).toLp (phase k)

def conjPhaseVec : Ltwo ν :=
  (MemLp.of_bound (Complex.continuous_conj.comp_stronglyMeasurable (phase_meas k)).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Complex.norm_conj]; exact (phase_norm k) _)).toLp (fun x => conj ((phase k) x))

def phaseRank : Ltwo ν →L[ℂ] Ltwo ν :=
  (innerSL ℂ ((conjPhaseVec k) ν)).smulRight ((Complex.I/(2*k.q)) • (phaseVec k) ν)

theorem phaseRank_ae (f : Ltwo ν) :
    (fun x => (phaseRank k) ν f x) =ᵐ[ν] fun x => ∫ y, (Complex.I/(2*k.q))*(phase k) x*(phase k) y*f y ∂ν := by
  have hphase : (fun x => (phaseVec k) ν x) =ᵐ[ν] (phase k) := MemLp.coeFn_toLp _
  have hcphase : (fun y => (conjPhaseVec k) ν y) =ᵐ[ν] fun y => conj ((phase k) y) := MemLp.coeFn_toLp _
  have h : ⟪(conjPhaseVec k) ν, f⟫_ℂ = ∫ y, (phase k) y * f y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcphase] with y hy
    simp [RCLike.inner_apply,hy,mul_comm]
  change (fun x => (⟪(conjPhaseVec k) ν,f⟫_ℂ • ((Complex.I/(2*k.q)) • (phaseVec k) ν)) x) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_smul (⟪(conjPhaseVec k) ν,f⟫_ℂ) ((Complex.I/(2*k.q)) • (phaseVec k) ν),
    Lp.coeFn_smul (Complex.I/(2*k.q)) ((phaseVec k) ν), hphase] with x hx hx' hx''
  simp only [Pi.smul_apply,smul_eq_mul] at hx hx'
  rw [hx,hx',hx'',h,← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by ring

theorem tailPair_meas (positive : Bool) (x : ℝ) :
    StronglyMeasurable ((tailPair k) positive x) := by
  unfold tailPair
  have h1 : StronglyMeasurable (fun q : ℝ × ℝ => (tailFactor k) positive x q.2) :=
    ((tailFactor_meas k) positive).comp_measurable (measurable_const.prodMk measurable_snd)
  exact (h1.mul ((tailFactor_meas k) positive)).integral_prod_right'

theorem tailPair_bound (positive : Bool) (x y : ℝ) :
    ‖(tailPair k) positive x y‖ ≤ 1/‖k.q‖ := by
  by_cases h : side positive x ∧ side positive y
  · have he := (same_side_decomposition k) positive x y h
    have htail : (tailPair k) positive x y = physicalGreen k x y - Complex.I/(2*k.q)*(phase k) x*(phase k) y := by rw [he]; ring
    rw [htail]
    have hp : ‖Complex.I/(2*k.q)*(phase k) x*(phase k) y‖ ≤ 1/(2*‖k.q‖) := by
      rw [norm_mul,norm_mul,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
      have hx := (phase_norm k) x
      have hy := (phase_norm k) y
      have hh : ‖(phase k) x‖*‖(phase k) y‖ ≤ 1 := by nlinarith [mul_le_mul hx hy (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
      rw [mul_assoc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/(2*‖k.q‖))
    calc
      _ ≤ ‖physicalGreen k x y‖+‖Complex.I/(2*k.q)*(phase k) x*(phase k) y‖ := norm_sub_le _ _
      _ ≤ 1/(2*‖k.q‖)+1/(2*‖k.q‖) := add_le_add (physicalGreen_norm k x y) hp
      _ = _ := by ring
  · rw [tailPair_eq,if_neg h,norm_zero]; positivity

def outgoingGreen : Ltwo ν →L[ℂ] Ltwo ν :=
  (phaseRank k) ν + (tailOp k) ν hm true + (tailOp k) ν hm false

theorem outgoingGreen_nuclear [Nontrivial (Ltwo ν)] :
    ∃ P : NuclearPresentation (Ltwo ν), P.operator = (outgoingGreen k) ν hm := by
  obtain ⟨P,hP⟩ := rankOne_nuclear ((Complex.I/(2*k.q)) • (phaseVec k) ν) (innerSL ℂ ((conjPhaseVec k) ν))
  obtain ⟨Q,hQ⟩ := (tailOp_nuclear k) ν hm true
  obtain ⟨R,hR⟩ := (tailOp_nuclear k) ν hm false
  obtain ⟨S,hS⟩ := nuclear_add P Q
  obtain ⟨T,hT⟩ := nuclear_add S R
  exact ⟨T,by rw [hT,hS,hP,hQ,hR]; rfl⟩

theorem outgoingGreen_ae (f : Ltwo ν) :
    (fun x => (outgoingGreen k) ν hm f x) =ᵐ[ν] fun x => ∫ y, physicalGreen k x y * f y ∂ν := by
  let a := (phaseRank k) ν f
  let b := (tailOp k) ν hm true f
  let c := (tailOp k) ν hm false f
  have h : (outgoingGreen k) ν hm f = a+b+c := rfl
  rw [h]
  filter_upwards [Lp.coeFn_add (a+b) c,Lp.coeFn_add a b,(phaseRank_ae k) ν f,
    (tailOp_ae k) ν hm true f,(tailOp_ae k) ν hm false f] with x habc hab ha hb hc
  simp only [Pi.add_apply] at habc hab
  change a x = _ at ha
  change b x = _ at hb
  change c x = _ at hc
  rw [habc,hab,ha,hb,hc]
  have h1 : Integrable (fun y => (Complex.I/(2*k.q))*(phase k) x*(phase k) y*f y) ν := by
    apply bounded_product_integrable ν _ ((phase_meas k).const_mul _) (1/(2*‖k.q‖)) (fun y => ?_) f
    rw [norm_mul,norm_mul,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
    rw [mul_assoc]
    have hh : ‖(phase k) x‖*‖(phase k) y‖ ≤ 1 := by
      simpa using mul_le_mul ((phase_norm k) x) ((phase_norm k) y) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/(2*‖k.q‖))
  have h2 := bounded_product_integrable ν _ ((tailPair_meas k) true x) (1/‖k.q‖) ((tailPair_bound k) true x) f
  have h3 := bounded_product_integrable ν _ ((tailPair_meas k) false x) (1/‖k.q‖) ((tailPair_bound k) false x) f
  rw [← integral_add h1 h2]
  have hadd := integral_add (h1.add h2) h3
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (Complex.I/(2*k.q))*(phase k) x*(phase k) y*f y + (tailPair k) true x y*f y + (tailPair k) false x y*f y = physicalGreen k x y*f y
    rw [green_tail_decomposition]
    ring

section physical
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm couplingOp)
variable (base : Profile)

theorem physical_operator_factorization (σ : ℝ) (z : ℂ) :
    physicalOperator k base σ z =
      (outgoingGreen k base.measure base.measure_firstMoment) * couplingOp base σ z := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [physicalOperator_ae k base σ z f,
    outgoingGreen_ae k base.measure base.measure_firstMoment (couplingOp base σ z f)] with x hx hy
  change physicalOperator k base σ z f x = (outgoingGreen k base.measure base.measure_firstMoment (couplingOp base σ z f)) x
  rw [hx,hy]
  have hc : (fun y => couplingOp base σ z f y) =ᵐ[base.measure] fun y => couplingWeight base σ z y*f y :=
    weightedMul_ae _ _ _ _ f
  apply integral_congr_ae
  filter_upwards [hc] with y hy
  rw [hy]
  ring

theorem physicalOperator_nuclear (σ : ℝ) (z : ℂ) :
    M15.Fredholm.Nuclear (physicalOperator k base σ z) := by
  obtain ⟨P,hP⟩ := outgoingGreen_nuclear k base.measure base.measure_firstMoment
  rw [physical_operator_factorization,← hP]
  exact P.astra_nuclear.right _

end physical
end M15.Jost522.Fredholm.ComplexWave
