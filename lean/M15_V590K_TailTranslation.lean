import M15_V590K_HolomorphicIntegral

noncomputable section
open Set Filter Topology MeasureTheory
namespace M15.HolomorphicVolterra

theorem translate_tail_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), f (x+t)) = ∫ t in Ioi x, f t := by
  have h := (measurePreserving_add_right volume x).integral_comp'
    (f:=MeasurableEquiv.addRight x) ((Ioi x).indicator f)
  rw [integral_indicator measurableSet_Ioi] at h
  rw [← integral_indicator measurableSet_Ioi]
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with t
  change (Ioi (0:ℝ)).indicator (fun t => f (x+t)) t = (Ioi x).indicator f (t+x)
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),indicator_of_mem (show t+x ∈ Ioi x by simpa using ht),add_comm]
  · rw [indicator_of_not_mem (show t ∉ Ioi 0 from ht),indicator_of_not_mem (show t+x ∉ Ioi x by simpa using ht)]

theorem translate_tail_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : IntegrableOn f (Ioi x)) :
    IntegrableOn (fun t : ℝ => f (x+t)) (Ioi (0:ℝ)) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  have hi := (measurePreserving_add_right volume x).integrable_comp hf.aestronglyMeasurable |>.mpr hf
  apply hi.congr
  filter_upwards [] with t
  change (Ioi x).indicator f (t+x) = (Ioi (0:ℝ)).indicator (fun t => f (x+t)) t
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),indicator_of_mem (show t+x ∈ Ioi x by simpa using ht),add_comm]
  · rw [indicator_of_not_mem (show t ∉ Ioi 0 from ht),indicator_of_not_mem (show t+x ∉ Ioi x by simpa using ht)]

def decayMajor (R C : ℝ) (t : ℝ) := C/(R+t)^6

theorem decayMajor_integrable {R C : ℝ} (hR : 0 < R) :
    IntegrableOn (decayMajor R C) (Ioi (0:ℝ)) := by
  have hi : IntegrableOn (fun x : ℝ => x^(-6:ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  apply ((translate_tail_integrable hi).const_mul C).congr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have h : 0 ≤ R+t := by linarith [(show 0 < t from ht)]
  unfold decayMajor
  rw [Real.rpow_neg h,show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]

theorem decayMajor_integral {R C : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (0:ℝ), decayMajor R C t) = C/(5*R^5) := by
  have he : (∫ t in Ioi (0:ℝ), decayMajor R C t) =
      ∫ t in Ioi (0:ℝ), C*(R+t)^(-6:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change C/(R+t)^6 = C*(R+t)^(-6:ℝ)
    rw [Real.rpow_neg (by linarith [(show 0 < t from ht)] : 0 ≤ R+t),show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]
  rw [he,integral_const_mul,translate_tail_integral (fun x : ℝ => x^(-6:ℝ)) R,integral_Ioi_rpow_of_lt (by norm_num) hR]
  norm_num
  rw [Real.rpow_neg hR.le,show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
  ring

theorem decayMajor_small {C : ℝ} (_hC : 0 ≤ C) :
    ∃ R > 0, ∀ x ≥ R, (∫ t in Ioi (0:ℝ), decayMajor x C t) < 1 := by
  refine ⟨max 1 (C+1),by positivity,fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxC : C+1 ≤ x := (le_max_right _ _).trans hx
  rw [decayMajor_integral (by linarith : 0 < x),div_lt_iff₀ (by positivity)]
  have hpow : x ≤ x^5 := by
    calc
      x = x*1 := by ring
      _ ≤ x*x^4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hx1) (by linarith)
      _ = x^5 := by ring
  linarith

end M15.HolomorphicVolterra
