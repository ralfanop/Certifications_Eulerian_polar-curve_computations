import M15_V607R_JetAdmissibility
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Causal integration preserves polynomial-growth logarithmic jets,
because exponential decay controls every spatial power. Coefficients
are actual absolutely convergent integrals, not moving cutoffs. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

def causalDomain : Set (ℝ×ℝ) := {z | 1≤z.1 ∧ z.1<z.2}

theorem causalWeight_ge (z : ℝ×ℝ) (hz : z∈causalDomain) : 1≤z.2 := hz.1.trans hz.2.le

def dampedCausalIntegral (f : ℝ×ℝ→ℂ) (s : ℝ) : ℂ :=
  ∫ v in Ioi s, (Real.exp (s-v):ℂ)*f (s,v)

def dampedIntegrand (f : ℝ×ℝ→ℂ) (s v : ℝ) : ℂ := (Real.exp (s-v):ℂ)*f (s,v)

theorem dampedCausalIntegral_meas {f : ℝ×ℝ→ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (dampedCausalIntegral f) := by
  have h : StronglyMeasurable (fun z : ℝ×ℝ => dampedIntegrand f z.1 z.2) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_fst.sub continuous_snd))).stronglyMeasurable.mul hf
  have h' := (h.indicator (measurableSet_lt measurable_fst measurable_snd)).integral_prod_right' (ν:=volume)
  convert h' using 1
  funext s
  unfold dampedCausalIntegral
  rw [← integral_indicator measurableSet_Ioi]
  rfl

def causalMomentConstant (p : ℕ) : ℝ := (2:ℝ)^p*(p.factorial:ℝ)*Real.exp 1

theorem causalMomentConstant_nonneg (p : ℕ) : 0≤causalMomentConstant p := by
  unfold causalMomentConstant; positivity

theorem damped_power_majorant {s v : ℝ} (hs : 1≤s) (hv : s<v) (p : ℕ) :
    Real.exp (s-v)*v^p≤causalMomentConstant p*s^p*Real.exp ((s-v)/2) := by
  let d := v-s
  have hd : 0≤d := sub_nonneg.mpr hv.le
  have hsv : v≤s*(1+d) := by dsimp [d]; nlinarith
  have h1 : (1+d)^p≤(2*(1+d/2))^p :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hfact : 0<(p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
  have h2 := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (1+d/2) (by positivity) p)
  rw [Real.exp_add] at h2
  have hs0 : 0≤s := by linarith
  have h3 : v^p≤s^p*((2:ℝ)^p*(Real.exp 1*Real.exp (d/2)*(p.factorial:ℝ))) := by
    calc
      v^p ≤ (s*(1+d))^p := pow_le_pow_left₀ (by linarith) hsv _
      _ = s^p*(1+d)^p := by rw [mul_pow]
      _ ≤ s^p*(2*(1+d/2))^p := mul_le_mul_of_nonneg_left h1 (pow_nonneg hs0 _)
      _ = s^p*(2^p*(1+d/2)^p) := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (pow_nonneg hs0 _)
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_
  unfold causalMomentConstant
  rw [show s-v = -d by dsimp [d]; ring]
  rw [show Real.exp (-d)*(s^p*(2^p*(Real.exp 1*Real.exp (d/2)*(p.factorial:ℝ))))=
      (2^p*(p.factorial:ℝ)*Real.exp 1*s^p)*(Real.exp (-d)*Real.exp (d/2)) by ring,
    ← Real.exp_add]
  congr 1
  ring

theorem halfCausalMass (s : ℝ) :
    IntegrableOn (fun v : ℝ => Real.exp ((s-v)/2)) (Ioi s) ∧
    (∫ v in Ioi s, Real.exp ((s-v)/2))=2 := by
  have he : (fun v : ℝ => Real.exp ((s-v)/2))=
      fun v => Real.exp (s/2)*Real.exp ((-1/2:ℝ)*v) := by
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine ⟨(integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) s).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0)]
  rw [show -Real.exp ((-1/2:ℝ)*s)/(-1/2)=2*Real.exp (-(s/2)) by ring_nf]
  rw [← mul_assoc,mul_comm (Real.exp (s/2)) 2,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem dampedCausalIntegral_bound {f : ℝ×ℝ→ℂ} (hf : StronglyMeasurable f)
    {C : ℝ} (hC : 0≤C) (p : ℕ) (hb : ∀ z∈causalDomain, ‖f z‖≤C*z.2^p)
    {s : ℝ} (hs : 1≤s) :
    IntegrableOn (dampedIntegrand f s) (Ioi s) ∧
    ‖dampedCausalIntegral f s‖≤2*C*causalMomentConstant p*s^p := by
  let D := fun v : ℝ => (C*causalMomentConstant p*s^p)*Real.exp ((s-v)/2)
  have hD : IntegrableOn D (Ioi s) := (halfCausalMass s).1.const_mul _
  have hm : StronglyMeasurable (dampedIntegrand f s) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.sub continuous_id))).stronglyMeasurable.mul
      (hf.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hb' (v : ℝ) (hv : v∈Ioi s) : ‖dampedIntegrand f s v‖≤D v := by
    have hv' : s<v := hv
    unfold dampedIntegrand D
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      Real.exp (s-v)*‖f (s,v)‖ ≤ Real.exp (s-v)*(C*v^p) :=
        mul_le_mul_of_nonneg_left (hb (s,v) ⟨hs,hv'⟩) (Real.exp_pos _).le
      _ = C*(Real.exp (s-v)*v^p) := by ring
      _ ≤ C*(causalMomentConstant p*s^p*Real.exp ((s-v)/2)) :=
        mul_le_mul_of_nonneg_left (damped_power_majorant hs hv' p) hC
      _ = _ := by ring
  have hi := hD.mono' hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono hb')
  refine ⟨hi,?_⟩
  unfold dampedCausalIntegral
  change ‖∫ v in Ioi s,dampedIntegrand f s v‖≤_
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm hD
    ((ae_restrict_mem measurableSet_Ioi).mono hb')).trans_eq ?_)
  unfold D
  rw [integral_const_mul,(halfCausalMass s).2]
  ring

theorem WeightedLogBound.causalIntegration {f : ℝ→(ℝ×ℝ)→ℂ} {N : ℕ}
    (h : WeightedLogBound causalDomain Prod.snd f N)
    (hm : ∀ᶠ ell in atTop, StronglyMeasurable (f ell)) :
    WeightedLogBound (Ici (1:ℝ)) id (fun ell s => dampedCausalIntegral (f ell) s) N := by
  obtain ⟨C,p,hC,hb⟩ := h
  refine ⟨2*C*causalMomentConstant p,p,by have := causalMomentConstant_nonneg p; positivity,?_⟩
  filter_upwards [hb,hm,logRate_eventual_unit] with ell hb hm he
  intro s hs
  exact ((dampedCausalIntegral_bound hm (mul_nonneg hC (pow_nonneg he.1 _)) p hb hs).2).trans_eq (by simp only [id_eq]; ring)

def integralLogJet (Q : ℕ→(ℝ×ℝ)→ℂ[X]) (m : ℕ) (s : ℝ) : ℂ[X] :=
  ∑ a ∈ Finset.range (m+1), Polynomial.C (dampedCausalIntegral (fun z => (Q m z).coeff a) s)*Polynomial.X^a

theorem integralLogJet_coeff (Q : ℕ→(ℝ×ℝ)→ℂ[X]) (m a : ℕ) (s : ℝ) :
    (integralLogJet Q m s).coeff a=
      if a≤m then dampedCausalIntegral (fun z => (Q m z).coeff a) s else 0 := by
  classical
  unfold integralLogJet
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

theorem integralLogJet_admissible {Q : ℕ→(ℝ×ℝ)→ℂ[X]} (hQ : JetAdmissible causalDomain Prod.snd Q) :
    JetAdmissible (Ici (1:ℝ)) id (integralLogJet Q) := by
  refine ⟨?_,fun m a=>?_⟩
  · intro m s
    unfold integralLogJet
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  · simp only [integralLogJet_coeff]
    by_cases h : a≤m
    · simp only [h,if_pos]
      exact ⟨dampedCausalIntegral_meas (hQ.2 m a).1,
        (hQ.2 m a).2.causalIntegration (Eventually.of_forall (fun _ => (hQ.2 m a).1))⟩
    · simp only [h,if_false]
      exact ⟨stronglyMeasurable_const,WeightedLogBound.zero _⟩

end M15.Normalized.ComplexGeometry
