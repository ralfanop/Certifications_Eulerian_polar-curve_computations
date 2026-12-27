import M15_V607S_AdditiveLogJets
import M15_V607R_ExponentialJet

/-! Backward Laplace transport of the absolute polynomial log layers.
The rate is at least one, including the slowest zero-energy radial sector. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def backwardDamping (a : ℝ) (z : ℝ×ℝ) : ℂ :=
  (Real.exp ((a-1)*(z.1-z.2)):ℂ)

def backwardLaplace (a : ℝ) (f : ℝ→ℂ) (s : ℝ) : ℂ :=
  dampedCausalIntegral (fun z => backwardDamping a z*f z.2) s

theorem backwardDamping_meas (a : ℝ) : StronglyMeasurable (backwardDamping a) := by
  unfold backwardDamping
  exact (show Continuous (fun z : ℝ×ℝ => (Real.exp ((a-1)*(z.1-z.2)):ℂ)) by fun_prop).stronglyMeasurable

theorem backwardDamping_bound {a : ℝ} (ha : 1≤a) :
    WeightedLogBound causalDomain Prod.snd (fun _ => backwardDamping a) 0 := by
  refine weightedBound_of_constant (C:=1) (p:=0) zero_le_one (fun z hz => ?_)
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hz.2.le)
  simp only [backwardDamping,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,pow_zero,mul_one]
  exact Real.exp_le_one_iff.mpr h

theorem backwardLaplace_eq (a : ℝ) (f : ℝ→ℂ) (s : ℝ) :
    backwardLaplace a f s=∫ v in Ioi s,(Real.exp (a*(s-v)):ℂ)*f v := by
  unfold backwardLaplace dampedCausalIntegral backwardDamping
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change (Real.exp (s-v):ℂ)*((Real.exp ((a-1)*(s-v)):ℂ)*f v)=(Real.exp (a*(s-v)):ℂ)*f v
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  congr 3
  ring

theorem backwardLaplace_meas (a : ℝ) {f : ℝ→ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (backwardLaplace a f) :=
  dampedCausalIntegral_meas ((backwardDamping_meas a).mul (hf.comp_measurable measurable_snd))

theorem backwardLaplace_integrable_bound {a C : ℝ} (ha : 1≤a) (hC : 0≤C)
    {f : ℝ→ℂ} (hf : StronglyMeasurable f)
    (h : ∀ v≥1, ‖f v‖≤C) {s : ℝ} (hs : 1≤s) :
    IntegrableOn (fun v => (Real.exp (a*(s-v)):ℂ)*f v) (Ioi s) ∧
      ‖backwardLaplace a f s‖≤2*C*causalMomentConstant 0 := by
  have H := dampedCausalIntegral_bound
    ((backwardDamping_meas a).mul (hf.comp_measurable measurable_snd))
    hC 0 (fun z hz => ?_) hs
  · constructor
    · convert H.1 using 1
      funext v
      change (Real.exp (a*(s-v)):ℂ)*f v=(Real.exp (s-v):ℂ)*((Real.exp ((a-1)*(s-v)):ℂ)*f v)
      rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
      congr 3
      ring
    · simpa only [backwardLaplace,pow_zero,mul_one] using H.2
  · have hfactor : ‖backwardDamping a z‖≤1 := by
      have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hz.2.le)
      simp only [backwardDamping,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr hh
    change ‖backwardDamping a z*f z.2‖≤C*z.2^0
    rw [norm_mul,pow_zero,mul_one]
    exact (mul_le_mul hfactor (h z.2 (causalWeight_ge z hz)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def backwardLogJet (a : ℝ) (Q : ℕ→ℝ→ℂ[X]) : ℕ→ℝ→ℂ[X] :=
  integralLogJet (scaleLogJet (backwardDamping a) (fun m z => Q m z.2))

theorem backwardLogJet_admissible {a : ℝ} (ha : 1≤a) {Q : ℕ→ℝ→ℂ[X]}
    (hQ : JetAdmissible (Ici (1:ℝ)) id Q) :
    JetAdmissible (Ici (1:ℝ)) id (backwardLogJet a Q) := by
  have h := hQ.pullback (E:=causalDomain) (v:=Prod.snd) Prod.snd measurable_snd
    (fun z hz => causalWeight_ge z hz) (fun z hz => ⟨zero_le_one.trans (causalWeight_ge z hz),le_rfl⟩)
  exact integralLogJet_admissible (h.scale causalWeight_ge (backwardDamping_meas a) (backwardDamping_bound ha))

theorem backwardLogJet_transfer {a : ℝ} (ha : 1≤a)
    {f : ℝ→ℝ→ℂ} {Q : ℕ→ℝ→ℂ[X]}
    (hQ : JetAdmissible (Ici (1:ℝ)) id Q)
    (hf : HasWeightedLogJet (Ici (1:ℝ)) id f Q)
    (hm : ∀ᶠ ell in atTop, StronglyMeasurable (f ell)) :
    HasWeightedLogJet (Ici (1:ℝ)) id (fun ell => backwardLaplace a (f ell)) (backwardLogJet a Q) := by
  have hq := hQ.pullback (E:=causalDomain) (v:=Prod.snd) Prod.snd measurable_snd
    (fun z hz => causalWeight_ge z hz) (fun z hz => ⟨zero_le_one.trans (causalWeight_ge z hz),le_rfl⟩)
  have hj := hf.pullback (E:=causalDomain) (v:=Prod.snd) Prod.snd
    (fun z hz => causalWeight_ge z hz) (fun z hz => ⟨zero_le_one.trans (causalWeight_ge z hz),le_rfl⟩)
  exact (hj.scale causalWeight_ge (backwardDamping_bound ha)).causalIntegration
    (hq.scale causalWeight_ge (backwardDamping_meas a) (backwardDamping_bound ha))
    (hm.mono fun _ h => (backwardDamping_meas a).mul (h.comp_measurable measurable_snd))

end M15.Normalized.ComplexGeometry
