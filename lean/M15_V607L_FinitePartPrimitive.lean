import M15_V607L_TailPicard
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Convergent tails used to define finite parts with explicit radial
error bounds. The subtraction is integrated before taking the limit. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Filter Topology MeasureTheory
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem powerTail_integrable {p : ℕ} (hp : 0<p) {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun t : ℝ => 1/t^(p+1)) (Ioi a) := by
  have h : (-((p+1:ℕ):ℝ)) < -1 := by push_cast; exact neg_lt_neg (by exact_mod_cast Nat.lt_succ_of_le hp)
  refine (integrableOn_Ioi_rpow_of_lt h ha).congr_fun ?_ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [Real.rpow_neg (ha.trans ht).le,Real.rpow_natCast,one_div]

theorem dyadic_power_tail {p : ℕ} (hp : 0<p) {a : ℝ} (ha : 0<a) :
    (∫ t in Ioi a,1/t^(p+1))=1/((p:ℝ)*a^p) := by
  have h : (-((p+1:ℕ):ℝ)) < -1 := by push_cast; exact neg_lt_neg (by exact_mod_cast Nat.lt_succ_of_le hp)
  calc
    _ = ∫ t in Ioi a,t^(-((p+1:ℕ):ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [Real.rpow_neg (ha.trans ht).le,Real.rpow_natCast,one_div]
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt h ha]
      push_cast
      rw [show -((p:ℝ)+1)+1=-(p:ℝ) by ring,Real.rpow_neg ha.le,Real.rpow_natCast]
      field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne',ha.ne'] <;> ring

theorem tail_integrable_of_power {f : ℝ→E} (hf : ContinuousOn f (Ici 1))
    {C : ℝ} (hC : 0≤C) {p : ℕ} (hp : 0<p)
    (hb : ∀ t≥1, ‖f t‖≤C/t^(p+1)) : IntegrableOn f (Ioi 1) := by
  have hi := (powerTail_integrable hp zero_lt_one).const_mul C
  apply hi.mono' ((hf.mono (Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Pi.mul_apply,mul_one_div] using hb t ht.le

theorem tail_integral_power_bound {f : ℝ→E} (hf : ContinuousOn f (Ici 1))
    {C : ℝ} (hC : 0≤C) {p : ℕ} (hp : 0<p)
    (hb : ∀ t≥1, ‖f t‖≤C/t^(p+1)) {a : ℝ} (ha : 1≤a) :
    ‖∫ t in Ioi a,f t‖≤C/((p:ℝ)*a^p) := by
  have hfi := (tail_integrable_of_power hf hC hp hb).mono_set (Ioi_subset_Ioi ha)
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hi := (powerTail_integrable hp ha0).const_mul C
  refine (norm_integral_le_integral_norm _).trans ?_
  have H := integral_mono_ae hfi.norm hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Pi.mul_apply,mul_one_div] using hb t (ha.trans ht.le))
  rw [integral_const_mul,dyadic_power_tail hp ha0] at H
  exact H.trans_eq (by ring)

def tailPrimitive (f : ℝ→E) (t : ℝ) : E :=
  (∫ u in Ioi (1:ℝ),f u)-∫ u in (1:ℝ)..t,f u

theorem tailPrimitive_continuous (f : ℝ→E) (hf : Continuous f) :
    Continuous (tailPrimitive f) :=
  continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) _)

theorem tailPrimitive_eq {f : ℝ→E} (hf : Continuous f)
    (hi : IntegrableOn f (Ioi 1)) {t : ℝ} (ht : 1≤t) :
    tailPrimitive f t=∫ u in Ioi t,f u := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id
  have h2 := intervalIntegral_tendsto_integral_Ioi t (hi.mono_set (Ioi_subset_Ioi ht)) tendsto_id
  have h := h1.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => ∫ u in (1:ℝ)..t,f u) atTop (𝓝 _))
  have h' : Tendsto (fun b : ℝ => ∫ u in t..b,f u) atTop (𝓝 (tailPrimitive f t)) := by
    apply h.congr'
    filter_upwards [eventually_ge_atTop t] with b hb
    change (∫ u in (1:ℝ)..b,f u)-(∫ u in (1:ℝ)..t,f u)=∫ u in t..b,f u
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    abel
  exact tendsto_nhds_unique h' h2

/-- Subtracting a primitive whose derivative differs from the true
coefficient derivative by an integrable power tail gives a genuine
finite part, determined by an absolutely convergent integral. -/
theorem finitePart_of_derivative {f D H : ℝ→E}
    (hf : ∀ t≥1, HasDerivAt f (D t) t)
    (hD : ContinuousOn D (Ici 1)) (hH : Continuous H)
    {C : ℝ} (hC : 0≤C) {p : ℕ} (hp : 0<p)
    (hb : ∀ t≥1, ‖D t-H t‖≤C/t^(p+1)) :
    ∃ l : E,
      l=f 1+∫ u in Ioi (1:ℝ),D u-H u ∧
      Tendsto (fun t => f t-∫ u in (1:ℝ)..t,H u) atTop (𝓝 l) ∧
      ∀ t≥1, ‖f t-((∫ u in (1:ℝ)..t,H u)+l)‖≤C/((p:ℝ)*t^p) := by
  let Q := fun t => D t-H t
  have hQ := hD.sub hH.continuousOn
  have hi := tail_integrable_of_power hQ hC hp hb
  let l := f 1+∫ u in Ioi (1:ℝ),Q u
  have hFTC (t : ℝ) (ht : 1≤t) :
      f t-∫ u in (1:ℝ)..t,H u=f 1+∫ u in (1:ℝ)..t,Q u := by
    have hc := hD.mono (show Icc (1:ℝ) t ⊆ Ici 1 from fun _ hs => hs.1)
    have hDint : IntervalIntegrable D volume 1 t := hc.intervalIntegrable_of_Icc ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hf s (by rw [uIcc_of_le ht] at hs; exact hs.1)) hDint
    simp only [Q,intervalIntegral.integral_sub hDint (hH.intervalIntegrable _ _),h]
    abel
  have hlim := (intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id).const_add (f 1)
  have htlim : Tendsto (fun t => f t-∫ u in (1:ℝ)..t,H u) atTop (𝓝 l) :=
    hlim.congr' ((eventually_ge_atTop (1:ℝ)).mono fun t ht => (hFTC t ht).symm)
  refine ⟨l,rfl,htlim,fun t ht => ?_⟩
  have ht0 : 0<t := zero_lt_one.trans_le ht
  have htail : f t-((∫ u in (1:ℝ)..t,H u)+l)= -(∫ u in Ioi t,Q u) := by
    have hd := (intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi t (hi.mono_set (Ioi_subset_Ioi ht)) tendsto_id)
    have he : Tendsto (fun _ : ℝ => ∫ u in (1:ℝ)..t,Q u) atTop
        (𝓝 ((∫ u in Ioi (1:ℝ),Q u)-∫ u in Ioi t,Q u)) := by
      apply hd.congr'
      filter_upwards [eventually_ge_atTop t] with b hb
      have h1 : IntervalIntegrable Q volume 1 t := (hQ.mono (fun _ (hs : _∈Icc (1:ℝ) t) => hs.1)).intervalIntegrable_of_Icc ht
      have h2 : IntervalIntegrable Q volume t b := (hQ.mono (fun _ (hs : _∈Icc t b) => ht.trans hs.1)).intervalIntegrable_of_Icc hb
      change (∫ u in (1:ℝ)..b,Q u)-(∫ u in t..b,Q u)=∫ u in (1:ℝ)..t,Q u
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      abel
    have hh := tendsto_nhds_unique tendsto_const_nhds he
    calc
      _ = (f t-∫ u in (1:ℝ)..t,H u)-l := by abel
      _ = _ := by rw [hFTC t ht,hh]; dsimp [l]; abel
  rw [htail,norm_neg]
  exact tail_integral_power_bound hQ hC hp hb ht

end M15.Threshold
