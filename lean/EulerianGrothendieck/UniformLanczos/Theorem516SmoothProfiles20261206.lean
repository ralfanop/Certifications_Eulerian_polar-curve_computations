import UniformLanczos.ActualProfileRegularity20261205
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Set Metric Filter Finset
open scoped Topology ContDiff
open UniformLanczos.ActualFormalJacobiJets20261204
namespace UniformLanczos.Theorem516SmoothProfiles20261206

/-- The smooth compact-range map required in the proof of Theorem 5.16,
constructed from an existing Mathlib bump, not from a nonsmooth clamp. -/
def retract (c : ℝ) (η : ContDiffBump c) (x : ℝ) : ℝ :=
  c+η x*(x-c)

theorem retract_smooth (c : ℝ) (η : ContDiffBump c) :
    ContDiff ℝ ∞ (retract c η) := by
  unfold retract
  exact contDiff_const.add (η.contDiff.mul (contDiff_id.sub contDiff_const))

theorem retract_range (c : ℝ) (η : ContDiffBump c) (x : ℝ) :
    retract c η x ∈ Set.Icc (c-η.rOut) (c+η.rOut) := by
  have he : |retract c η x-c| ≤ η.rOut := by
    by_cases hx : dist x c ≤ η.rOut
    · rw [Real.dist_eq] at hx
      have h0 : 0≤η x := η.nonneg
      have h1 : η x≤1 := η.le_one
      rw [retract,add_sub_cancel_left,abs_mul,abs_of_nonneg h0]
      calc
        _ ≤ 1*|x-c| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ _ := by simpa using hx
    · have hzero := η.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
      simp [retract,hzero,η.rOut_pos.le]
  rw [abs_le] at he
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

theorem retract_identity (c : ℝ) (η : ContDiffBump c) :
    EqOn (retract c η) id (Metric.ball c η.rIn) := by
  intro x hx
  rw [retract,η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  simp

theorem retract_exterior (c : ℝ) (η : ContDiffBump c) :
    EqOn (retract c η) (fun _ => c) {x | η.rOut<dist x c} := by
  intro x hx
  have h : η.rOut≤dist x c := le_of_lt hx
  simp [retract,η.zero_of_le_dist h]

/-- Every compact positive interval admits the precise smooth
localization used in the manuscript, with a strictly positive compact
range. The inner interval is preserved pointwise on an open set. -/
theorem positive_profile_retraction (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ (c : ℝ) (η : ContDiffBump c),
      0<c-η.rOut ∧ Set.Icc a b ⊆ Metric.ball c η.rIn ∧
      ContDiff ℝ ∞ (retract c η) ∧
      (∀ x, retract c η x ∈ Set.Icc (c-η.rOut) (c+η.rOut)) ∧
      EqOn (retract c η) id (Metric.ball c η.rIn) := by
  let c := (a+b)/2
  let η : ContDiffBump c := ⟨(b-a)/2+a/3,(b-a)/2+2*a/3,
    by linarith,by linarith⟩
  refine ⟨c,η,by dsimp [c,η]; linarith,?_,
    retract_smooth c η,retract_range c η,retract_identity c η⟩
  intro x hx
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  dsimp [c,η]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

def extended (b : Profiles) (c : ℝ) (η : ContDiffBump c) : Profiles :=
  fun k x => b k (retract c η x)

theorem extended_smooth (b : Profiles) (c : ℝ) (η : ContDiffBump c)
    (hpos : 0<c-η.rOut)
    (hb : ∀ k,AnalyticOnNhd ℝ (b k) (Set.Ioi 0)) (k : ℕ) :
    ContDiff ℝ ∞ (extended b c η k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hp : retract c η x ∈ Set.Ioi (0:ℝ) :=
    hpos.trans_le (retract_range c η x).1
  exact ((hb k _ hp).contDiffAt).comp x (retract_smooth c η).contDiffAt

/-- All ordinary derivatives agree with the original profile on the
whole inner open ball. Thus no boundary artefact enters the literal
Taylor jet in (197). -/
theorem extended_jet_agreement (b : Profiles) (c : ℝ) (η : ContDiffBump c)
    (x : ℝ) (hx : x ∈ Metric.ball c η.rIn) (q : ℕ) (m : ℤ) :
    bondJet (extended b c η) x q m = bondJet b x q m := by
  have he (k : ℕ) : EqOn (extended b c η k) (b k) (Metric.ball c η.rIn) := by
    intro y hy
    unfold extended
    rw [retract_identity c η hy] <;> rfl
  unfold bondJet
  apply Finset.sum_congr rfl
  intro k hk
  rw [(he k).iteratedDeriv_of_isOpen Metric.isOpen_ball (q-k) hx]

/-- The exact global uniform derivative bound needed to instantiate
the finite Taylor remainder. Outside a compact ball the extended
function is locally constant, including for derivative order zero. -/
theorem extended_derivative_bound (b : Profiles) (c : ℝ) (η : ContDiffBump c)
    (hpos : 0<c-η.rOut) (hb : ∀ k,AnalyticOnNhd ℝ (b k) (Set.Ioi 0))
    (k n : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ x : ℝ, |iteratedDeriv n (extended b c η k) x|≤D := by
  have hs := extended_smooth b c η hpos hb k
  have hc : Continuous (iteratedDeriv n (extended b c η k)) :=
    ContDiff.continuous_iteratedDeriv' n ((contDiff_infty.mp hs) n)
  obtain ⟨D,hD⟩ := (isCompact_closedBall c η.rOut).exists_bound_of_continuousOn hc.continuousOn
  let A := |D|+|iteratedDeriv n (fun _ : ℝ => b k c) c|
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro x
  by_cases hx : x ∈ Metric.closedBall c η.rOut
  · have h := hD x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (by dsimp [A]; linarith [le_abs_self D,abs_nonneg (iteratedDeriv n (fun _ : ℝ => b k c) c)])
  · have hx' : η.rOut < dist x c := lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
    let U : Set ℝ := {y | η.rOut<dist y c}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hE : EqOn (extended b c η k) (fun _ : ℝ => b k c) U := by
      intro y hy
      unfold extended
      rw [retract_exterior c η hy]
    have h := hE.iteratedDeriv_of_isOpen hU n hx'
    rw [h]
    cases n with
    | zero => simp [A,iteratedDeriv_zero] <;> linarith [abs_nonneg D]
    | succ n =>
      have hconst : ∀ m : ℕ, iteratedDeriv (m+1) (fun _ : ℝ => b k c) = 0 := by
        intro m
        induction m with
        | zero =>
          funext y
          simp [iteratedDeriv_succ,iteratedDeriv_zero]
        | succ m ih =>
          rw [iteratedDeriv_succ,ih]
          funext y
          simp
      dsimp [A]
      rw [hconst n]
      simp

end UniformLanczos.Theorem516SmoothProfiles20261206
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.retract_smooth
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.retract_range
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.retract_identity
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.retract_exterior
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.positive_profile_retraction
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.extended_smooth
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.extended_jet_agreement
#print axioms UniformLanczos.Theorem516SmoothProfiles20261206.extended_derivative_bound
