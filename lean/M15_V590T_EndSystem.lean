import M15_V590S_ConnectorGronwall

/-! A fixed regular end, independent of the spectral frequency and of
the (possibly diverging) cutoff used by the holomorphic Volterra chart. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE

structure EndGeometry (k : ℝ) (n : ℕ) (R T : ℝ) where
  hk : 0 < k
  hn : 0 < n
  Rpos : 0 < R
  Tpos : 0 < T
  reg : ∀ z ∈ stripEnd R T, z ∈ regular k n ∧ z ∈ outer k n

theorem endGeometry_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (T : ℝ) (hT : 0 < T) (c : ℂ) :
    ∃ R : ℝ, Nonempty (EndGeometry k n R T) := by
  obtain ⟨R,C,hR,hC,h⟩ := strip_weighted_tail hk hn T c
  exact ⟨R,⟨hk,hn,hR,hT,fun z hz => ⟨(h z hz.1 hz.2).1,(h z hz.1 hz.2).2.1⟩⟩⟩

namespace EndGeometry
variable {k : ℝ} {n : ℕ} {R T : ℝ} (e : EndGeometry k n R T)

def domain (_e : EndGeometry k n R T) : Set ℂ := halfStrip R (-T) T

theorem regular {z : ℂ} (hz : z ∈ e.domain) : z ∈ regular k n ∧ z ∈ outer k n :=
  e.reg z (halfStrip_subset hz)

theorem shifted_mem {x y : ℝ} (hx : R < x) (hy : |y| < T) : shifted y x ∈ e.domain :=
  shifted_mem_halfStrip hx (abs_lt.mp hy).1 (abs_lt.mp hy).2

theorem real_mem {x : ℝ} (hx : R < x) : (x:ℂ) ∈ e.domain := by
  change R < (x:ℂ).re ∧ -T < (x:ℂ).im ∧ (x:ℂ).im < T
  simp [hx,e.Tpos]

theorem coeff_joint (c : ℂ) :
    ContinuousOn (fun p : ℂ × ℂ => farA k n c p.1 p.2) (univ ×ˢ e.domain) := by
  have hj : ContinuousOn (Jplus k n) e.domain :=
    (show AnalyticOnNhd ℂ (Jplus k n) e.domain from fun z hz => Jplus_analytic k n (e.regular hz).2).continuousOn
  have hp : ContinuousOn (P k n c) e.domain :=
    (show AnalyticOnNhd ℂ (P k n c) e.domain from fun z hz => P_analytic k n c (e.regular hz).1).continuousOn
  have hmap : MapsTo Prod.snd ((univ : Set ℂ) ×ˢ e.domain) e.domain := fun _ hp => hp.2
  have j := hj.comp continuous_snd.continuousOn hmap
  have p := hp.comp continuous_snd.continuousOn hmap
  exact (j.smul continuousOn_const).add ((j.mul (p.sub (continuous_fst.pow 2).continuousOn)).smul continuousOn_const)

theorem coeff_spatial (c q : ℂ) {f : ℂ → State} (hf : AnalyticOnNhd ℂ f e.domain) :
    AnalyticOnNhd ℂ (fun z => farA k n c q z (f z)) e.domain := by
  intro z hz
  have hj := Jplus_analytic k n (e.regular hz).2
  have hp := P_analytic k n c (e.regular hz).1
  simp only [farA_apply]
  exact (hj.mul (analytic_snd (hf z hz))).prod ((hj.mul (hp.sub analyticAt_const)).mul (analytic_fst (hf z hz)))

def system (c : ℂ) {z : ℂ} (hz : z ∈ e.domain) (v : State) : System where
  spatial := e.domain
  spatial_open := halfStrip_open _ _ _
  spatial_convex := halfStrip_convex _ _ _
  spectral := univ
  spectral_open := isOpen_univ
  anchor := z
  anchor_mem := hz
  initial := fun _ => v
  initial_analytic := analyticOnNhd_const
  A := farA k n c
  joint_cont := e.coeff_joint c
  spatial_apply := fun q _ _ hf => e.coeff_spatial c q hf
  spectral_apply := fun z _ _ hf => UniformBand.farA_spectral (k:=k) (n:=n) (c:=c) z hf

theorem system_deriv (c q : ℂ) {a z : ℂ} (ha : a ∈ e.domain) (hz : z ∈ e.domain) (v : State) :
    HasDerivAt ((e.system c ha v).solution q) (farA k n c q z ((e.system c ha v).solution q z)) z :=
  (e.system c ha v).solution_deriv (mem_univ q) hz

theorem system_initial (c q : ℂ) {a : ℂ} (ha : a ∈ e.domain) (v : State) :
    (e.system c ha v).solution q a = v :=
  (e.system c ha v).solution_anchor (mem_univ q)

theorem coeff_central (c q : ℂ) {B : ℝ} (hB : 0 < B) (hreg : globalStrip B ⊆ M15.Normalized.ComplexGeometry.regular k n)
    {z : ℂ} (hz : z ∈ e.domain) (hg : z ∈ globalStrip B) :
    farA k n c q z = centralA k n c q z := by
  apply farA_eq_central
  symm
  exact globalJ_tail k e.hk.le n hB hreg e.Rpos e.Tpos
    (fun w hw => (e.reg w hw).2) hg hz.1 (abs_lt.mpr hz.2)

end EndGeometry

/-- Real-axis uniqueness for the complex two-component system, on
an arbitrary finite interval (no holomorphic extension assumed). -/
theorem real_system_initial_unique {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → State →L[ℂ] State) (f g : ℝ → State)
    (hA : ContinuousOn A (Icc a b))
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (A t (g t)) t)
    (h0 : f a = g a) : f b = g b := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let u := fun t => f t-g t
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt u (A t (u t)) t := by
    simpa only [u,map_sub] using (hf t ht).sub (hg t ht)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=u) (f':= fun t => A t (u t))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (show ‖u a‖ ≤ 0 by simp [u,h0])
    (fun t ht => by
      rw [add_zero]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hC t ⟨ht.1,ht.2.le⟩).trans (le_max_left C 0)) (norm_nonneg _)))
    b ⟨hab,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end M15.Normalized.ComplexGeometry
