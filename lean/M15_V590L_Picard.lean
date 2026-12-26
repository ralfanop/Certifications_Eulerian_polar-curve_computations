import M15_V590L_VectorPrimitive

/-! Ordered Picard series for a complex linear system. The factorial
estimate is valid on every compact convex subset, not just on small
contraction neighbourhoods. The coefficients are actual linear maps. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Complex MeasureTheory Metric intervalIntegral
open scoped Interval Pointwise
namespace M15.CentralODE
open M15.HolomorphicVolterra

structure System where
  spatial : Set ℂ
  spatial_open : IsOpen spatial
  spatial_convex : Convex ℝ spatial
  spectral : Set ℂ
  spectral_open : IsOpen spectral
  anchor : ℂ
  anchor_mem : anchor ∈ spatial
  initial : ℂ → State
  initial_analytic : AnalyticOnNhd ℂ initial spectral
  A : ℂ → ℂ → State →L[ℂ] State
  joint_cont : ContinuousOn (fun p : ℂ × ℂ => A p.1 p.2) (spectral ×ˢ spatial)
  spatial_apply : ∀ q ∈ spectral, ∀ f : ℂ → State, AnalyticOnNhd ℂ f spatial →
    AnalyticOnNhd ℂ (fun z => A q z (f z)) spatial
  spectral_apply : ∀ z ∈ spatial, ∀ f : ℂ → State, AnalyticOnNhd ℂ f spectral →
    AnalyticOnNhd ℂ (fun q => A q z (f q)) spectral

namespace System
variable (d : System)

def iter (q : ℂ) : ℕ → ℂ → State
  | 0 => fun _ => d.initial q
  | m+1 => vectorPrimitive d.anchor (fun z => d.A q z (iter q m z))

theorem iter_spatial_analytic {q : ℂ} (hq : q ∈ d.spectral) (m : ℕ) :
    AnalyticOnNhd ℂ (d.iter q m) d.spatial := by
  induction m with
  | zero => exact fun _ _ => analyticAt_const
  | succ m ih =>
    exact vectorPrimitive_analytic d.spatial_convex d.spatial_open d.anchor_mem
      (d.spatial_apply q hq _ ih)

theorem iter_anchor (q : ℂ) (m : ℕ) : d.iter q (m+1) d.anchor = 0 :=
  vectorPrimitive_anchor _ _

theorem iter_deriv {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) (m : ℕ) :
    HasDerivAt (d.iter q (m+1)) (d.A q z (d.iter q m z)) z :=
  vectorPrimitive_deriv d.spatial_convex d.spatial_open d.anchor_mem hz
    (d.spatial_apply q hq _ (d.iter_spatial_analytic hq m))

theorem iter_bound {q : ℂ} (hq : q ∈ d.spectral) {K : Set ℂ} (hK : Convex ℝ K)
    (ha : d.anchor ∈ K) (hsub : K ⊆ d.spatial)
    {M V : ℝ} (hM : 0 ≤ M) (hV : 0 ≤ V) (hv : ‖d.initial q‖ ≤ V)
    (hA : ∀ z ∈ K, ‖d.A q z‖ ≤ M) (m : ℕ) :
    ∀ z ∈ K, ‖d.iter q m z‖ ≤ V*(M*‖z-d.anchor‖)^m/(m.factorial:ℝ) := by
  induction m with
  | zero =>
    intro z hz
    simpa [iter] using hv
  | succ m ih =>
    intro z hz
    let f := fun w => d.A q w (d.iter q m w)
    have hf := (d.spatial_apply q hq _ (d.iter_spatial_analytic hq m)).continuousOn
    have hcont := vectorIntegrand_cont d.spatial_convex d.anchor_mem (hsub hz) hf
    rw [iter,vectorPrimitive_eq_integral d.spatial_convex d.anchor_mem (hsub hz) hf]
    let C := V*(M*‖z-d.anchor‖)^(m+1)/(m.factorial:ℝ)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hb : ∀ t ∈ Icc (0:ℝ) 1, ‖(z-d.anchor) • f (seg d.anchor z t)‖ ≤ C*t^m := by
      intro t ht
      have hmem := seg_mem hK ha hz ht
      rw [norm_smul]
      calc
        _ ≤ ‖z-d.anchor‖*(‖d.A q (seg d.anchor z t)‖*‖d.iter q m (seg d.anchor z t)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖z-d.anchor‖*(M*(V*(M*‖seg d.anchor z t-d.anchor‖)^m/(m.factorial:ℝ))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hA _ hmem) (ih _ hmem) (norm_nonneg _) hM) (norm_nonneg _)
        _ = _ := by rw [seg_dist _ _ ht.1]; unfold C; rw [pow_succ,show M*(t*‖z-d.anchor‖)=(M*‖z-d.anchor‖)*t by ring,mul_pow]; ring
    have hci : Continuous (fun t : ℝ => C*t^m) := continuous_const.mul (continuous_id.pow _)
    calc
      _ ≤ ∫ t in (0:ℝ)..1, ‖(z-d.anchor) • f (seg d.anchor z t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0:ℝ)..1, C*t^m :=
        intervalIntegral.integral_mono_on (by norm_num) (hcont.norm.intervalIntegrable_of_Icc (by norm_num))
          (hci.intervalIntegrable _ _) hb
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ]
        push_cast
        simp only [one_pow,zero_pow (Nat.succ_ne_zero m),sub_zero]
        unfold C
        field_simp [show (m.factorial:ℝ) ≠ 0 by positivity,show (m:ℝ)+1 ≠ 0 by positivity]
        left; ring

theorem compact_convex_near {s : Set ℂ} (ho : IsOpen s) (hs : Convex ℝ s)
    {a z : ℂ} (ha : a ∈ s) (hz : z ∈ s) :
    ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ a ∈ K ∧ K ⊆ s ∧
      ∃ r > 0, ball z r ⊆ K := by
  let L := segment ℝ a z
  have hc : IsCompact L := by
    unfold L
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hl : L ⊆ s := hs.segment_subset ha hz
  obtain ⟨ε,hε,hsub⟩ := hc.exists_thickening_subset_open ho hl
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  let K := L + closedBall (0:ℂ) r
  have hK : IsCompact K := hc.add (isCompact_closedBall _ _)
  have hcv : Convex ℝ K := (convex_segment _ _).add (convex_closedBall _ _)
  have hmem : ∀ x ∈ L, x ∈ K := fun x hx =>
    ⟨x,hx,0,mem_closedBall_self hr.le,add_zero x⟩
  refine ⟨K,hK,hcv,hmem _ (left_mem_segment ℝ a z),?_,r,hr,?_⟩
  · rintro w ⟨x,hx,v,hv,rfl⟩
    apply hsub
    refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (by simpa [dist_eq_norm] using hv : ‖v‖ ≤ r).trans_lt (by dsimp [r]; linarith)
  · intro w hw
    refine ⟨z,right_mem_segment ℝ a z,w-z,?_,by ring⟩
    simpa [dist_eq_norm] using (mem_ball.mp hw).le

theorem uniform_bound {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hKs : K ⊆ d.spatial) (hLs : L ⊆ d.spectral) :
    ∃ M ≥ 0, ∀ q ∈ L, ∀ z ∈ K, ‖d.A q z‖ ≤ M := by
  obtain ⟨M,hM⟩ := (hL.prod hK).exists_bound_of_continuousOn
    (d.joint_cont.mono (Set.prod_mono hLs hKs))
  exact ⟨max M 0,le_max_right _ _,fun q hq z hz => (hM (q,z) ⟨hq,hz⟩).trans (le_max_left _ _)⟩

theorem uniform_initial {L : Set ℂ} (hL : IsCompact L) (hLs : L ⊆ d.spectral) :
    ∃ V ≥ 0, ∀ q ∈ L, ‖d.initial q‖ ≤ V := by
  obtain ⟨V,hV⟩ := hL.exists_bound_of_continuousOn (d.initial_analytic.continuousOn.mono hLs)
  exact ⟨max V 0,le_max_right _ _,fun q hq => (hV q hq).trans (le_max_left _ _)⟩

theorem local_uniform {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    ∃ r > 0, ball z r ⊆ d.spatial ∧ ∃ M V : ℝ, 0 ≤ M ∧ 0 ≤ V ∧
      ∀ m : ℕ, ∀ w ∈ ball z r, ‖d.iter q m w‖ ≤ V*M^m/(m.factorial:ℝ) := by
  obtain ⟨K,hK,hcv,ha,hKs,r,hr,hball⟩ := compact_convex_near d.spatial_open d.spatial_convex d.anchor_mem hz
  obtain ⟨M,hM,hMb⟩ := d.uniform_bound hK (isCompact_singleton (x:=q)) hKs (singleton_subset_iff.mpr hq)
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn
    ((continuous_id.sub continuous_const).continuousOn : ContinuousOn (fun w : ℂ => w-d.anchor) K)
  have hL0 : 0 ≤ max L 0 := le_max_right _ _
  refine ⟨r,hr,hball.trans hKs,M*max L 0,‖d.initial q‖,mul_nonneg hM hL0,norm_nonneg _,?_⟩
  intro m w hw
  apply (d.iter_bound hq hcv ha hKs hM (norm_nonneg _) le_rfl (hMb q (mem_singleton q)) m w (hball hw)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((hL w (hball hw)).trans (le_max_left _ _)) hM) _) (norm_nonneg _)

def solution (q z : ℂ) : State := ∑' m : ℕ, d.iter q m z

theorem solution_summable {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial) :
    Summable (fun m => ‖d.iter q m z‖) := by
  obtain ⟨r,hr,_,M,V,hM,hV,hb⟩ := d.local_uniform hq hz
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => hb m z (mem_ball_self hr))
  simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial M).mul_left V

theorem solution_spatial_analytic {q : ℂ} (hq : q ∈ d.spectral) :
    AnalyticOnNhd ℂ (d.solution q) d.spatial := by
  intro z hz
  obtain ⟨r,hr,hsub,M,V,hM,hV,hb⟩ := d.local_uniform hq hz
  have hs : Summable (fun m : ℕ => V*M^m/(m.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial M).mul_left V
  have h := Complex.differentiableOn_tsum_of_summable_norm hs
    (fun m => (d.iter_spatial_analytic hq m).differentiableOn.mono hsub) isOpen_ball hb
  exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr h z (mem_ball_self hr)

end System
end M15.CentralODE
