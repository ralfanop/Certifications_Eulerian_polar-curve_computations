import M15_V607L_TailPicard

/-! Linear Volterra transport on an oriented finite interval.
The error bound holds in either orientation, including zero length. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology MeasureTheory
open scoped Interval
namespace M15.Threshold
open M15.CentralODE

def connectorPicard (K : ℝ→State→L[ℂ] State) (a : ℝ) (v : State) : ℕ→ℝ→State
  | 0 => fun _ => v
  | n+1 => fun t => v+∫ s in a..t,K s (connectorPicard K a v n s)

theorem connectorPicard_continuousOn {K : ℝ→State→L[ℂ] State} {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b)) (v : State) (N : ℕ) :
    ContinuousOn (connectorPicard K a v N) (uIcc a b) := by
  induction N with
  | zero => exact continuousOn_const
  | succ N ih =>
    unfold connectorPicard
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval'
      (hK.clm_apply ih).intervalIntegrable left_mem_uIcc)

theorem connectorPicard_error {K : ℝ→State→L[ℂ] State} {a b : ℝ}
    (hK : ContinuousOn K (uIcc a b)) {z : ℝ→State}
    (hz : ∀ t∈uIcc a b, HasDerivAt z (K t (z t)) t)
    {M A e : ℝ} (hM : 0≤M) (hKb : ∀ t∈uIcc a b, ‖K t‖≤M)
    (hA : 0≤A) (hzA : ∀ t∈uIcc a b, ‖z t‖≤A)
    (he : 0≤e) (v : State) (hv : ‖z a-v‖≤e)
    (hs : M*|b-a|≤1/2) :
    ∀ N : ℕ, ∀ t∈uIcc a b,
      ‖z t-connectorPicard K a v N t‖≤2*e+2*A*(M*|b-a|)^N := by
  let q := M*|b-a|
  have hq : 0≤q := by dsimp [q]; positivity
  have hc : ContinuousOn z (uIcc a b) :=
    fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hF := hK.clm_apply hc
  intro N
  induction N with
  | zero =>
    intro t ht
    simp only [connectorPicard,pow_zero,mul_one]
    have h := norm_sub_le_norm_sub_add_norm_sub (z t) (z a) v
    linarith [norm_sub_le (z t) (z a),hzA t ht,hzA a left_mem_uIcc]
  | succ N ih =>
    intro t ht
    let p := connectorPicard K a v N
    let C := 2*e+2*A*q^N
    have hC : 0≤C := by dsimp [C]; positivity
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
    have hp := connectorPicard_continuousOn hK v N
    have hpc := (hK.clm_apply hp).mono hsub
    have hfc := hF.mono hsub
    have hZ : ∫ s in a..t,K s (z s)=z t-z a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hz s (hsub hs)) hfc.intervalIntegrable
    have hdiff : z t-connectorPicard K a v (N+1) t=
      z a-v+∫ s in a..t,K s (z s-p s) := by
      simp only [connectorPicard, map_sub]
      rw [intervalIntegral.integral_sub hfc.intervalIntegrable hpc.intervalIntegrable,hZ]
      abel
    have hbound : ∀ s∈uIoc a t, ‖K s (z s-p s)‖≤M*C := by
      intro s hs'
      have hmem := hsub (uIoc_subset_uIcc hs')
      exact ((K s).le_opNorm _).trans (mul_le_mul (hKb s hmem) (ih s hmem)
        (norm_nonneg _) hM)
    have hl : |t-a|≤|b-a| := by
      rw [mem_uIcc] at ht
      rcases ht with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
        linarith [h.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
        linarith [h.1]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [hdiff]
    refine (norm_add_le _ _).trans ((add_le_add hv hI).trans ?_)
    calc
      e+M*C*|t-a| ≤ e+M*C*|b-a| := add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _
      _ = e+q*C := by dsimp [q]; ring
      _ ≤ 2*e+2*A*(M*|b-a|)^(N+1) := by
        rw [pow_succ]
        dsimp [C,q]
        nlinarith [mul_le_mul_of_nonneg_right hs he]

end M15.Threshold
