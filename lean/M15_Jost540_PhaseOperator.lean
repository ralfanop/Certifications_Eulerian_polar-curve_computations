import M15_Jost540_TriangularTrace

/-! Lift the plane-wave conjugation from a pointwise identity to the actual
L² operators. This is the rank-one / Volterra decomposition of the pencil. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm
namespace Eulerian

local notation "H" => Ltwo potential.measure
local notation "Op" => H →L[ℂ] H

def phaseOp (positive : Bool) : Op :=
  weightedMul (fun x => planePhase (if positive then x else -x))
    (by cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      unfold planePhase <;> apply Continuous.stronglyMeasurable <;> fun_prop) 1
    (fun x => (planePhase_norm _).le)

theorem phaseOp_ae (positive : Bool) (f : H) :
    (fun x => phaseOp positive f x) =ᵐ[potential.measure]
      fun x => planePhase (if positive then x else -x)*f x :=
  weightedMul_ae _ _ _ _ f

theorem phaseOp_inverse_left : phaseOp false * phaseOp true = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [phaseOp_ae false (phaseOp true f), phaseOp_ae true f] with x h1 h2
  change phaseOp false (phaseOp true f) x = f x
  rw [h1,h2]
  simp only [Bool.false_eq_true,if_false,if_true,← mul_assoc,planePhase_inverse,one_mul]

theorem phaseOp_inverse_right : phaseOp true * phaseOp false = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [phaseOp_ae true (phaseOp false f), phaseOp_ae false f] with x h1 h2
  change phaseOp true (phaseOp false f) x = f x
  rw [h1,h2]
  simp only [Bool.false_eq_true,if_false,if_true,← mul_assoc]
  rw [mul_comm (planePhase x),planePhase_inverse,one_mul]

def rankKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k _ y := (Complex.I/2)*couplingWeight σ z y
  measurable_k := ((couplingWeight_cont σ z).stronglyMeasurable.comp_measurable measurable_snd).const_mul _
  bound := (1+‖(σ:ℂ)*z‖)/2
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    linarith [couplingWeight_norm σ z y]

theorem phase_operator_decomposition (σ : ℝ) (z : ℂ) :
    phaseOp false * (potential.G * couplingOp σ z) * phaseOp true =
      (rankKernel σ z).op potential.measure -
        (concreteVolterraKernel σ z).op potential.measure := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let V := (concreteVolterraKernel σ z).op potential.measure
  let R := (rankKernel σ z).op potential.measure
  filter_upwards [phaseOp_ae false ((potential.G * couplingOp σ z) (phaseOp true f)),
      concrete_pencil_kernel σ z (phaseOp true f),
      ((rankKernel σ z).toL2 potential.measure).operator_ae f,
      ((concreteVolterraKernel σ z).toL2 potential.measure).operator_ae f,
      Lp.coeFn_sub (R f) (V f)] with x h1 h2 hR hV hsub
  change phaseOp false ((potential.G * couplingOp σ z) (phaseOp true f)) x = (R f - V f) x
  rw [h1,h2,hsub]
  simp only [Bool.false_eq_true,if_false,Pi.sub_apply]
  change R f x = ∫ y, (Complex.I/2)*couplingWeight σ z y * f y ∂potential.measure at hR
  change V f x = ∫ y, gapKernel x y*couplingWeight σ z y*f y ∂potential.measure at hV
  rw [hR,hV,← integral_const_mul]
  have hf : Integrable (fun y => f y) potential.measure := (Lp.memLp f).integrable (by norm_num)
  have hr : Integrable (fun y => (Complex.I/2)*couplingWeight σ z y*f y) potential.measure :=
    hf.bdd_mul ((rankKernel σ z).row_meas x).aestronglyMeasurable
      ⟨_,(rankKernel σ z).norm_le x⟩
  have hv : Integrable (fun y => gapKernel x y*couplingWeight σ z y*f y) potential.measure :=
    hf.bdd_mul ((concreteVolterraKernel σ z).row_meas x).aestronglyMeasurable
      ⟨_,(concreteVolterraKernel σ z).norm_le x⟩
  rw [← integral_sub hr hv]
  apply integral_congr_ae
  filter_upwards [phaseOp_ae true f] with y hy
  rw [hy]
  simp only [if_true]
  calc
    _ = (planePhase (-x)*freeGreen x y*planePhase y)*couplingWeight σ z y*f y := by ring
    _ = _ := by rw [phase_conjugated_green]; ring

def constantVector : H :=
  (memLp_const (1:ℂ)).toLp (fun _ : ℝ => 1)

def dualWeight (σ : ℝ) (z : ℂ) : H :=
  (MemLp.of_bound (Complex.continuous_conj.comp_stronglyMeasurable
    (couplingWeight_cont σ z).stronglyMeasurable).aestronglyMeasurable
    (1+‖(σ:ℂ)*z‖) (ae_of_all _ fun x => by
      rw [Complex.norm_conj]; exact couplingWeight_norm σ z x)).toLp
    (fun x => conj (couplingWeight σ z x))

theorem rankKernel_rank_one (σ : ℝ) (z : ℂ) :
    (rankKernel σ z).op potential.measure =
      (innerSL ℂ (dualWeight σ z)).smulRight ((Complex.I/2) • constantVector) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have he : ⟪dualWeight σ z, f⟫_ℂ =
      ∫ y, couplingWeight σ z y * f y ∂potential.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(show (fun y => dualWeight σ z y) =ᵐ[potential.measure]
      fun y => conj (couplingWeight σ z y) from MemLp.coeFn_toLp _)] with y hy
    simp [RCLike.inner_apply,hy,mul_comm]
  filter_upwards [((rankKernel σ z).toL2 potential.measure).operator_ae f,
      Lp.coeFn_smul (⟪dualWeight σ z,f⟫_ℂ) ((Complex.I/2) • constantVector),
      Lp.coeFn_smul (Complex.I/2) constantVector,
      (show (fun x => constantVector x) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _)] with x hx h1 h2 h3
  change (rankKernel σ z).op potential.measure f x =
    (⟪dualWeight σ z,f⟫_ℂ • ((Complex.I/2) • constantVector)) x
  rw [hx,h1]
  simp only [Pi.smul_apply,smul_eq_mul] at h2 ⊢
  rw [h2,h3,mul_one,he]
  change (∫ y, (Complex.I/2)*couplingWeight σ z y*f y ∂potential.measure) =
    (∫ y, couplingWeight σ z y*f y ∂potential.measure)*(Complex.I/2)
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by ring

theorem rankKernel_trace {κ : Type*} (e : HilbertBasis κ ℂ H) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,((rankKernel σ z).op potential.measure) (e j)⟫_ℂ) =
      ∫ y, (Complex.I/2)*couplingWeight σ z y ∂potential.measure := by
  rw [rankKernel_rank_one]
  let u := (Complex.I/2) • constantVector
  let ell := innerSL ℂ (dualWeight σ z)
  have h := rankOne_trace_sum e u ell
  calc
    _ = ell u := by simpa only [smulRight_apply,inner_smul_right,ell,u] using h
    _ = _ := by
      change ⟪dualWeight σ z,u⟫_ℂ = _
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(show (fun y => dualWeight σ z y) =ᵐ[potential.measure]
        fun y => conj (couplingWeight σ z y) from MemLp.coeFn_toLp _),
        (show (fun y => constantVector y) =ᵐ[potential.measure] fun _ => 1 from MemLp.coeFn_toLp _),
        Lp.coeFn_smul (Complex.I/2) constantVector] with y hw hc hu
      change u y = _ at hu
      rw [RCLike.inner_apply,hw,hu]
      simp [hc,mul_comm]

theorem rankKernel_diagonal_summable {κ : Type*} (e : HilbertBasis κ ℂ H) (σ : ℝ) (z : ℂ) :
    Summable (fun j => ⟪e j,((rankKernel σ z).op potential.measure) (e j)⟫_ℂ) := by
  rw [rankKernel_rank_one]
  simpa only [smulRight_apply,inner_smul_right] using
    (rankOne_trace_norm_bound e ((Complex.I/2) • constantVector)
      (innerSL ℂ (dualWeight σ z))).1.of_norm

theorem concrete_volterra_first_trace {κ : Type*} (e : HilbertBasis κ ℂ H) (σ : ℝ) (z : ℂ) :
    (∑' j, ⟪e j,((concreteVolterraKernel σ z).op potential.measure) (e j)⟫_ℂ) = 0 := by
  let T := potential.G * couplingOp σ z
  let S := phaseOp false * T * phaseOp true
  let R := (rankKernel σ z).op potential.measure
  let V := (concreteVolterraKernel σ z).op potential.measure
  have hT : M15.Fredholm.Nuclear T := potential.G_astra_nuclear.right _
  have hS : M15.Fredholm.Nuclear S := (hT.left _).right _
  have he : S = R-V := phase_operator_decomposition σ z
  have hV : V = R-S := by rw [he]; abel
  have hs : Summable (fun j => ⟪e j,S (e j)⟫_ℂ) := M15.Fredholm.trace_summable e hS
  have hr := rankKernel_diagonal_summable e σ z
  have ht : M15.Fredholm.tr e S = M15.Fredholm.tr e T :=
    M15.Fredholm.trace_similarity e hT _ _ phaseOp_inverse_right
  have htrace : M15.Fredholm.tr e T = ∫ x, (Complex.I/2)*couplingWeight σ z x ∂potential.measure := by
    rw [M15.Fredholm.tr,concrete_weighted_first_trace e σ z]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp [freeGreen,waveKernel_diag]
  change (∑' j, ⟪e j,V (e j)⟫_ℂ) = 0
  rw [hV]
  simp only [sub_apply,inner_sub_right]
  rw [hr.tsum_sub hs,rankKernel_trace e σ z]
  change _ - M15.Fredholm.tr e S = 0
  rw [ht,htrace,sub_self]

theorem concrete_volterra_all_power_traces {κ : Type*} (e : HilbertBasis κ ℂ H)
    (σ : ℝ) (z : ℂ) (n : ℕ) :
    (∑' j, ⟪e j,((concreteVolterraKernel σ z).op potential.measure^(n+1)) (e j)⟫_ℂ) = 0 := by
  cases n with
  | zero => simpa using concrete_volterra_first_trace e σ z
  | succ n => exact concrete_volterra_higher_traces e σ z n

end Eulerian
end M15.Jost522.Fredholm
