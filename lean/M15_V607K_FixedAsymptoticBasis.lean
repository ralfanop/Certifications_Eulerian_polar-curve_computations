import M15_V607K_InnerCoefficients

/-! A fixed, frequency-independent basis at infinity is obtained as the
actual zero-frequency free-frame limit. Its Wronskian is one. The
choice of the matching radius is absent from these limiting data. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
namespace M15.Threshold

theorem tail_limit_of_increment {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ→E} {L : ℝ} (hL : 0≤L)
    (h : ∀ a b : ℝ, 0≤a → a≤b → ‖f b-f a‖≤L*(1/(1+a)-1/(1+b))) :
    ∃ u : E, Tendsto f atTop (𝓝 u) ∧ ∀ a≥0, ‖u-f a‖≤L/(1+a) := by
  have hl (a b : ℝ) (ha : 0≤a) (hab : a≤b) : ‖f b-f a‖≤L/(1+a) := by
    have hb : 0≤b := ha.trans hab
    calc
      _ ≤ L*(1/(1+a)-1/(1+b)) := h a b ha hab
      _ ≤ L*(1/(1+a)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hL
      _ = _ := by ring
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let N := L/ε+1
    have hN : 0≤N := by dsimp [N]; positivity
    refine ⟨N,fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have hsmall (t : ℝ) (ht : N≤t) : L/(1+t)<ε := by
      have ht0 := hN.trans ht
      apply (div_lt_iff₀ (by linarith : 0<1+t)).mpr
      have hh : L≤ε*(t-1) := by
        have h' : L/ε≤t-1 := by dsimp [N] at ht; linarith
        simpa [mul_comm] using (div_le_iff₀ hε).mp h'
      nlinarith
    rcases le_total a b with hab|hba
    · rw [norm_sub_rev]; exact (hl a b (hN.trans ha) hab).trans_lt (hsmall a ha)
    · exact (hl b a (hN.trans hb) hba).trans_lt (hsmall b hb)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u,hu,fun a ha => ?_⟩
  apply le_of_tendsto (hu.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop a] with b hb
  exact hl a b ha hb

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.SpatialContinuation M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem zeroFrame_limit_exists (v : State) :
    ∃ u : State, Tendsto (fun t => g.innerFrame c v 0 t) atTop (𝓝 u) := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  obtain ⟨u,hu,_⟩ := tail_limit_of_increment (E:=State) (f:=fun t => g.innerFrame c v 0 t)
    (L:=K*(Real.exp K*‖v‖)) (by positivity)
    (fun a b ha hab => (h v 0 b (ha.trans hab) (by simp)).2 a b ha hab le_rfl)
  exact ⟨u,hu⟩

def asymptoticData (v : State) : State := Classical.choose (g.zeroFrame_limit_exists c v)

theorem asymptoticData_limit (v : State) :
    Tendsto (fun t => g.innerFrame c v 0 t) atTop (𝓝 (g.asymptoticData c v)) :=
  Classical.choose_spec (g.zeroFrame_limit_exists c v)

theorem asymptoticData_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (t : ℝ), 0≤t →
      ‖g.asymptoticData c v-g.innerFrame c v 0 t‖≤K*(Real.exp K*‖v‖)/(1+t) := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  refine ⟨K,hK,fun v t ht => ?_⟩
  obtain ⟨u,hu,hb⟩ := tail_limit_of_increment (E:=State) (f:=fun t => g.innerFrame c v 0 t)
    (L:=K*(Real.exp K*‖v‖)) (by positivity)
    (fun a b ha hab => (h v 0 b (ha.trans hab) (by simp)).2 a b ha hab le_rfl)
  have he := tendsto_nhds_unique hu (g.asymptoticData_limit c v)
  simpa [← he] using hb t ht

def frameDet (a b : State) : ℂ := a.1*b.2-a.2*b.1

theorem parityFrameDet_one (w : ℂ) (t : ℝ) :
    frameDet (g.innerFrame c (1,0) w t) (g.innerFrame c (0,1) w t)=1 := by
  have h := g.parityWronskian_one c (-w^2) t
  have hc := regularCS_identity w t
  unfold frameDet innerFrame regularFrame
  simp only [evenBasis,oddBasis,evenMom,oddMom] at h
  dsimp
  linear_combination (regularC w t^2-w^2*regularS w t^2)*h+hc

theorem asymptoticDataDet_one :
    frameDet (g.asymptoticData c (1,0)) (g.asymptoticData c (0,1))=1 := by
  have hE := g.asymptoticData_limit c (1,0)
  have hO := g.asymptoticData_limit c (0,1)
  have h : Tendsto (fun t => (g.innerFrame c (1,0) 0 t).1*(g.innerFrame c (0,1) 0 t).2-
      (g.innerFrame c (1,0) 0 t).2*(g.innerFrame c (0,1) 0 t).1) atTop
      (𝓝 ((g.asymptoticData c (1,0)).1*(g.asymptoticData c (0,1)).2-
        (g.asymptoticData c (1,0)).2*(g.asymptoticData c (0,1)).1)) :=
    (((continuous_fst.tendsto (g.asymptoticData c (1,0))).comp hE).mul
      ((continuous_snd.tendsto (g.asymptoticData c (0,1))).comp hO)).sub
      (((continuous_snd.tendsto (g.asymptoticData c (1,0))).comp hE).mul
      ((continuous_fst.tendsto (g.asymptoticData c (0,1))).comp hO))
  change Tendsto (fun t => frameDet (g.innerFrame c (1,0) 0 t) (g.innerFrame c (0,1) 0 t))
    atTop (𝓝 (frameDet (g.asymptoticData c (1,0)) (g.asymptoticData c (0,1)))) at h
  simp only [g.parityFrameDet_one] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem asymptoticData_even_ne : g.asymptoticData c (1,0)≠0 := by
  intro h
  have H := g.asymptoticDataDet_one c
  simp [h,frameDet] at H

theorem asymptoticData_odd_ne : g.asymptoticData c (0,1)≠0 := by
  intro h
  have H := g.asymptoticDataDet_one c
  simp [h,frameDet] at H

end M15.Normalized.ComplexGeometry.LogGeometry
