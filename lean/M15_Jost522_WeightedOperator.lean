import M15_Jost522_ConcreteGreen
import M15_Jost522_FinalBridge
import Mathlib.Analysis.SpecificLimits.Normed

/-! Weighted multiplication, convergence-based inversion at unit frequency,
and the concrete outgoing relative operator. -/
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm

variable {ν : Measure ℝ}

def mulMem (m : ℝ → ℂ) (hm : StronglyMeasurable m) (c : ℝ)
    (hc : ∀ x, ‖m x‖ ≤ c) (f : Ltwo ν) : MemLp (fun x => m x * f x) 2 ν := by
  exact (Lp.memLp f).mul (memLp_top_of_bound hm.aestronglyMeasurable c (ae_of_all _ hc))

def weightedMulL (m : ℝ → ℂ) (hm : StronglyMeasurable m) (c : ℝ)
    (hc : ∀ x, ‖m x‖ ≤ c) : Ltwo ν →ₗ[ℂ] Ltwo ν where
  toFun f := (mulMem m hm c hc f).toLp (fun x => m x*f x)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mulMem m hm c hc (f+g)).coeFn_toLp,
      (mulMem m hm c hc f).coeFn_toLp,(mulMem m hm c hc g).coeFn_toLp,
      Lp.coeFn_add f g,Lp.coeFn_add ((mulMem m hm c hc f).toLp _) ((mulMem m hm c hc g).toLp _)]
      with x hfg hf hg hsum hs
    simp only [Pi.add_apply] at hs hsum
    rw [hfg,hs,hf,hg,hsum,mul_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [(mulMem m hm c hc (z • f)).coeFn_toLp,
      (mulMem m hm c hc f).coeFn_toLp,Lp.coeFn_smul z f,
      Lp.coeFn_smul z ((mulMem m hm c hc f).toLp _)]
      with x hzf hf hsm hs
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul] at hsm hs ⊢
    rw [hzf,hs,hf,hsm]
    ring

theorem weightedMulL_bound (m : ℝ → ℂ) (hm : StronglyMeasurable m) (c : ℝ)
    (hc : ∀ x, ‖m x‖ ≤ c) (f : Ltwo ν) :
    ‖weightedMulL m hm c hc f‖ ≤ c * ‖f‖ := by
  change ‖(mulMem m hm c hc f).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have hc₀ : 0 ≤ c := (norm_nonneg (m 0)).trans (hc 0)
  have h : eLpNorm (fun x => m x*f x) 2 ν ≤ eLpNorm ((c:ℂ) • (fun x => f x)) 2 ν :=
    eLpNorm_mono_ae (ae_of_all _ fun x => by
      simp only [norm_mul,Pi.smul_apply,smul_eq_mul,Complex.norm_real,Real.norm_of_nonneg hc₀]
      exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))
  rw [eLpNorm_const_smul] at h
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by rw [enorm_eq_nnnorm]; exact ENNReal.coe_ne_top)
    (Lp.memLp f).2.ne) h).trans_eq ?_
  rw [ENNReal.toReal_mul,enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm,
    Complex.norm_real,Real.norm_of_nonneg hc₀]
  rfl

def weightedMul (m : ℝ → ℂ) (hm : StronglyMeasurable m) (c : ℝ)
    (hc : ∀ x, ‖m x‖ ≤ c) : Ltwo ν →L[ℂ] Ltwo ν :=
  (weightedMulL m hm c hc).mkContinuous c (weightedMulL_bound m hm c hc)

theorem weightedMul_ae (m : ℝ → ℂ) (hm : StronglyMeasurable m) (c : ℝ)
    (hc : ∀ x, ‖m x‖ ≤ c) (f : Ltwo ν) :
    (fun x => weightedMul m hm c hc f x) =ᵐ[ν] fun x => m x*f x :=
  (mulMem m hm c hc f).coeFn_toLp

theorem weightedMul_comp (m n : ℝ → ℂ) (hm : StronglyMeasurable m)
    (hn : StronglyMeasurable n) (c d : ℝ) (hc : ∀ x, ‖m x‖ ≤ c)
    (hd : ∀ x, ‖n x‖ ≤ d) (e : ℝ) (he : ∀ x, ‖m x*n x‖ ≤ e) :
    (weightedMul m hm c hc : Ltwo ν →L[ℂ] Ltwo ν).comp
      (weightedMul n hn d hd) =
      weightedMul (fun x => m x*n x) (hm.mul hn) e he := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [weightedMul_ae m hm c hc (weightedMul n hn d hd f),
    weightedMul_ae n hn d hd f,weightedMul_ae (fun x => m x*n x) (hm.mul hn) e he f]
    with x hmn h2 h3
  change weightedMul m hm c hc (weightedMul n hn d hd f) x =
    weightedMul (fun x => m x*n x) (hm.mul hn) e he f x
  rw [hmn,h2,h3,mul_assoc]

-- Jacobson's lemma in its constructive, two-sided form.
theorem jacobson_inverse {R : Type*} [Ring R] (a b q : R)
    (hl : (1+b*a)*q=1) (hr : q*(1+b*a)=1) :
    (1+a*b)*(1-a*q*b)=1 ∧ (1-a*q*b)*(1+a*b)=1 := by
  constructor
  · calc
      (1+a*b)*(1-a*q*b) = 1+a*b-a*((1+b*a)*q)*b := by noncomm_ring
      _ = 1 := by rw [hl]; noncomm_ring
  · calc
      (1-a*q*b)*(1+a*b) = 1+a*b-a*(q*(1+b*a))*b := by noncomm_ring
      _ = 1 := by rw [hr]; noncomm_ring

theorem norm_small_jacobson {R : Type*} [NormedRing R] [CompleteSpace R]
    (a b : R) (h : ‖b*a‖ < 1) :
    ∃ q : R, (1+a*b)*q=1 ∧ q*(1+a*b)=1 := by
  let q := ∑' n : ℕ, (-(b*a))^n
  have hn : ‖-(b*a)‖ < 1 := by simpa using h
  have hl : (1+b*a)*q=1 := by simpa [q] using mul_neg_geom_series (-(b*a)) hn
  have hr : q*(1+b*a)=1 := by simpa [q] using geom_series_mul_neg (-(b*a)) hn
  exact ⟨1-a*q*b,jacobson_inverse a b q hl hr⟩

variable (ν) [IsFiniteMeasure ν] (hm : Integrable (fun x : ℝ => |x|) ν)

theorem relative_outgoing_nuclear [Nontrivial (Ltwo ν)]
    (m : ℝ → ℂ) (hmel : StronglyMeasurable m) (c : ℝ) (hc : ∀ x, ‖m x‖ ≤ c) :
    ∃ P : NuclearPresentation (Ltwo ν),
      P.operator = (outgoingGreen ν hm).comp (weightedMul m hmel c hc) := by
  obtain ⟨P,hP⟩ := outgoingGreen_nuclear ν hm
  let Q := P.rightMultiply (weightedMul m hmel c hc)
  exact ⟨Q,by rw [show Q.operator = P.operator.comp (weightedMul m hmel c hc) from P.rightMultiply_operator _,hP]⟩

theorem relative_outgoing_ae (m : ℝ → ℂ) (hmel : StronglyMeasurable m)
    (c : ℝ) (hc : ∀ x, ‖m x‖ ≤ c) (f : Ltwo ν) :
    (fun x => (outgoingGreen ν hm).comp (weightedMul m hmel c hc) f x)
      =ᵐ[ν] fun x => ∫ y, freeGreen x y * m y * f y ∂ν := by
  filter_upwards [outgoingGreen_ae ν hm (weightedMul m hmel c hc f)] with x hx
  change outgoingGreen ν hm (weightedMul m hmel c hc f) x = _ at hx ⊢
  rw [hx]
  apply integral_congr_ae
  filter_upwards [weightedMul_ae m hmel c hc f] with y hy
  rw [hy,mul_assoc]

end M15.Jost522.Fredholm
