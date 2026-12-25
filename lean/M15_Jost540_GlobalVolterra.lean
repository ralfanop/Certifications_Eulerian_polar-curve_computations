import M15_Jost540_ParamPhysicalKernel

/-! Factorially convergent operator Neumann series on the actual weighted L²
space, without a small-coupling or high-frequency restriction. -/
noncomputable section
set_option maxHeartbeats 2500000
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric

variable (P : Profile)
local notation "H" => Ltwo P.measure
local notation "Op" => H →L[ℂ] H
local notation "K" => concreteVolterraKernel P
def volterraOp (σ : ℝ) (z : ℂ) : Op := (K σ z).op P.measure
local notation "A" => volterraOp P
local notation "m" => P.measure.real univ
local notation "C" => fun (σ : ℝ) (z : ℂ) => 1+‖(σ:ℂ)*z‖

theorem volterra_row_norm (σ : ℝ) (z : ℂ) (x : ℝ) :
    ‖((K σ z).toL2 P.measure).row x‖ ≤ Real.sqrt m * C σ z := by
  let L := (K σ z).toL2 P.measure
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hc : 0 ≤ C σ z := by positivity
  have he : ‖L.row x‖^2 = ∫ y, ‖L.k x y‖^2 ∂P.measure := by
    rw [L2Kernel.row, row_norm_sq]
    simp only [RCLike.norm_conj]
  have hi : Integrable (fun y => ‖L.k x y‖^2) P.measure :=
    (integrable_const ((C σ z)^2)).mono'
      (((K σ z).row_meas x).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖‖(K σ z).k x y‖^2‖ ≤ (C σ z)^2
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((K σ z).norm_le x y) 2)
  have hle : ‖L.row x‖^2 ≤ m * (C σ z)^2 := by
    rw [he, ← smul_eq_mul, ← integral_const]
    apply integral_mono hi (integrable_const _)
    exact fun y => pow_le_pow_left₀ (norm_nonneg _) ((K σ z).norm_le x y) 2
  have hs : (Real.sqrt m * C σ z)^2 = m * (C σ z)^2 := by
    rw [mul_pow,Real.sq_sqrt hm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hc)).mp (hle.trans_eq hs.symm)

theorem volterra_raw_bound (σ : ℝ) (z : ℂ) (f : H) (x : ℝ) :
    ‖((K σ z).toL2 P.measure).raw f x‖ ≤ Real.sqrt m * C σ z * ‖f‖ :=
  (((K σ z).toL2 P.measure).raw_bound f x).trans
    (mul_le_mul_of_nonneg_right (volterra_row_norm P σ z x) (norm_nonneg _))

theorem volterra_iterate_ae (σ : ℝ) (z : ℂ) (f : H) (n : ℕ) :
    (fun x => ((A σ z)^(n+1) : Op) f x) =ᵐ[P.measure]
      homogeneousIter P.measure (couplingWeight P σ z) (((K σ z).toL2 P.measure).raw f) n := by
  induction n with
  | zero => simpa only [Nat.zero_add,pow_one,homogeneousIter] using
      ((K σ z).toL2 P.measure).operator_raw_ae f
  | succ n ih =>
    rw [pow_succ']
    filter_upwards [((K σ z).toL2 P.measure).operator_ae (((A σ z)^(n+1):Op) f)] with x hx
    change (A σ z) (((A σ z)^(n+1):Op) f) x = _
    rw [show (A σ z) (((A σ z)^(n+1):Op) f) x = _ from hx,homogeneousIter]
    apply integral_congr_ae
    filter_upwards [ih] with y hy
    change gapKernel x y * couplingWeight P σ z y * (((A σ z)^(n+1):Op) f y) = _
    rw [hy]

theorem volterra_power_pointwise (σ : ℝ) (z : ℂ) (f : H) (n : ℕ) :
    ∀ᵐ x ∂P.measure, ‖((A σ z)^(n+1):Op) f x‖ ≤
      (Real.sqrt m * C σ z * ‖f‖) * ((C σ z*m)^n/(n.factorial:ℝ)) := by
  filter_upwards [volterra_iterate_ae P σ z f n] with x hx
  rw [hx]
  exact homogeneous_iterate_bound P.measure (couplingWeight P σ z) (((K σ z).toL2 P.measure).raw f)
    (couplingWeight_cont P σ z) (((K σ z).toL2 P.measure).raw_meas f)
    (C σ z) _ (couplingWeight_norm P σ z) (volterra_raw_bound P σ z f) n x

theorem volterra_power_norm (σ : ℝ) (z : ℂ) (n : ℕ) :
    ‖((A σ z)^(n+1):Op)‖ ≤ (C σ z*m)*((C σ z*m)^n/(n.factorial:ℝ)) := by
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hc : 0 ≤ C σ z := by positivity
  have hn : 0 ≤ (C σ z*m)^n/(n.factorial:ℝ) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let L := Real.sqrt m * C σ z * ‖f‖ * ((C σ z*m)^n/(n.factorial:ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hle : ‖((A σ z)^(n+1):Op) f‖^2 ≤ m*L^2 := by
    rw [ltwo_norm_sq,← smul_eq_mul,← integral_const]
    apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide)) (integrable_const _)
    filter_upwards [volterra_power_pointwise P σ z f n] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have he : m*L^2 = ((C σ z*m)*((C σ z*m)^n/(n.factorial:ℝ))*‖f‖)^2 := by
    dsimp [L]
    rw [mul_pow,mul_pow,mul_pow, Real.sq_sqrt hm]
    ring
  rw [he] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle

theorem volterra_power_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n : ℕ => ‖((A σ z)^n : Op)‖) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (volterra_power_norm P σ z)
    ((Real.summable_pow_div_factorial (C σ z*m)).mul_left _)

end M15.Jost522.Fredholm.Parametric

namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

theorem summable_power_inverse (V : Op) (h : Summable (fun n : ℕ => ‖V^n‖)) :
    IsUnit (1-V) ∧ Ring.inverse (1-V) = ∑' n : ℕ, V^n := by
  have hs : Summable (fun n : ℕ => V^n) := h.of_norm
  let B := ∑' n : ℕ, V^n
  have hL : V*B = ∑' n : ℕ, V^(n+1) := by
    rw [← hs.tsum_mul_left]
    simp_rw [pow_succ']
  have hR : B*V = ∑' n : ℕ, V^(n+1) := by
    rw [← hs.tsum_mul_right]
    simp_rw [pow_succ]
  have hB : B = 1 + ∑' n : ℕ, V^(n+1) := by
    simpa only [pow_zero] using hs.tsum_eq_zero_add
  have hl : (1-V)*B = 1 := by rw [sub_mul,one_mul,hL,hB]; abel
  have hr : B*(1-V) = 1 := by rw [mul_sub,mul_one,hR,hB]; abel
  have hu := isUnit_iff_exists.mpr ⟨B,hl,hr⟩
  refine ⟨hu,?_⟩
  calc
    Ring.inverse (1-V) = Ring.inverse (1-V)*((1-V)*B) := by rw [hl,mul_one]
    _ = B := by rw [← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]

theorem summable_power_trace {ι : Type*} (e : HilbertBasis ι ℂ E)
    (V H : Op) (hV : Summable (fun n : ℕ => ‖V^n‖)) (hH : Nuclear H) :
    tr e (Ring.inverse (1-V)*H) = ∑' n : ℕ, tr e (V^n*H) := by
  obtain ⟨L,hL⟩ := trace_pairing e hH
  have hs : HasSum (fun n : ℕ => V^n) (Ring.inverse (1-V)) := by
    rw [(summable_power_inverse V hV).2]
    exact hV.of_norm.hasSum
  have ht := hs.mapL L
  simp_rw [hL] at ht
  exact ht.tsum_eq.symm

theorem rank_one_unit [Nontrivial E] (u : E) (ell : E →L[ℂ] ℂ) (h : 1+ell u ≠ 0) :
    IsUnit (1+updateRank u ell) := by
  let R := updateRank u ell
  let a := (1+ell u)⁻¹
  have hR : R*R = ell u • R := by
    simpa only [mul_one,one_apply] using updateRank_square u ell (1:Op)
  have ha : a+a*ell u = 1 := by
    calc
      a + a * ell u = a*(1+ell u) := by ring
      _ = 1 := inv_mul_cancel₀ h
  let Q := 1-a • R
  have hl : (1+R)*Q = 1 := by
    dsimp [Q]
    simp only [add_mul,mul_sub,mul_one,one_mul,mul_smul_comm,hR,smul_smul]
    rw [smul_add,smul_smul,← add_smul,ha,one_smul,add_sub_cancel_right]
  have hr : Q*(1+R) = 1 := by
    dsimp [Q]
    simp only [mul_add,sub_mul,mul_one,one_mul,smul_mul_assoc,hR,smul_smul]
    rw [show (1-a • R+(R-(a*ell u) • R)) = 1+R-((a+a*ell u) • R) by rw [add_smul]; abel,
      ha,one_smul,add_sub_cancel_right]
  exact isUnit_iff_exists.mpr ⟨Q,hl,hr⟩

end M15.Fredholm

namespace M15.Jost522.Fredholm.Parametric

variable (P : Profile)

open M15.Fredholm
local notation "H" => Ltwo P.measure
local notation "Op" => H →L[ℂ] H

theorem volterra_inverse_unit (σ : ℝ) (z : ℂ) :
    IsUnit (1-volterraOp P σ z) :=
  (summable_power_inverse _ (volterra_power_summable P σ z)).1

theorem volterra_inverse_series (σ : ℝ) (z : ℂ) :
    Ring.inverse (1-volterraOp P σ z) = ∑' n : ℕ, (volterraOp P σ z)^n :=
  (summable_power_inverse _ (volterra_power_summable P σ z)).2

theorem volterra_inverse_trace_zero {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ℝ) (z : ℂ) :
    tr e (Ring.inverse (1-volterraOp P σ z)*volterraOp P σ z) = 0 := by
  have hn : Nuclear (volterraOp P σ z) := concrete_volterra_nuclear P σ z
  rw [summable_power_trace e _ _ (volterra_power_summable P σ z) hn]
  simp only [← pow_succ]
  have h (n : ℕ) : tr e (volterraOp P σ z^(n+1)) = 0 :=
    concrete_volterra_all_power_traces P e σ z n
  simp_rw [h]
  exact tsum_zero

theorem global_volterra_solution_inverse (σ : ℝ) (z : ℂ) :
    Ring.inverse (1-volterraOp P σ z) (constantVector P) = scaledSolutionVector P σ z 1 := by
  have h := scaledSolutionVector_eq P σ z 1
  rw [one_smul] at h
  rw [← h]
  change (Ring.inverse (1-volterraOp P σ z)*(1-volterraOp P σ z)) _ = _
  rw [Ring.inverse_mul_cancel _ (volterra_inverse_unit P σ z),one_apply]

theorem global_rank_correction (σ : ℝ) (z : ℂ) :
    1 + (innerSL ℂ (dualWeight P σ z))
      (Ring.inverse (1-volterraOp P σ z) ((Complex.I/2) • constantVector P)) =
      concreteMinorDet P σ z := by
  rw [map_smul,global_volterra_solution_inverse P σ z,map_smul]
  rw [concrete_integral_minor_jost_pais P]
  unfold concreteAmplitude incomingAmplitude
  congr 1
  change (Complex.I/2)*⟪dualWeight P σ z,scaledSolutionVector P σ z 1⟫_ℂ = _
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(show (fun y => dualWeight P σ z y) =ᵐ[P.measure]
      fun y => conj (couplingWeight P σ z y) from MemLp.coeFn_toLp _),
      scaledSolutionVector_ae P σ z 1] with y hw hf
  rw [RCLike.inner_apply, hw, hf]
  simp only [RCLike.conj_conj, smul_eq_mul]
  unfold scaledSolution scaledWeight
  simp only [one_mul]
  ring

end M15.Jost522.Fredholm.Parametric
