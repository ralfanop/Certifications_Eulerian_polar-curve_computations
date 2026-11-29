import UniformLanczos.ActualProfileWindow20261129
import UniformLanczos.Rate514Residual

noncomputable section
open Set Real UniformLanczos
open UniformLanczos.Profile UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.Rate514 UniformLanczos.ActualProfileWindow20261129
namespace UniformLanczos.ProfileGlobalAnchoredLip20261129

/-- The actual inverse profile is uniformly Lipschitz above any positive threshold. -/
theorem inverse_slope {t a b : ℝ} (ht : 0 < t) (ha : t ≤ a) (hab : a ≤ b) :
    ξ t * (ξ b - ξ a) ≤ b-a := by
  have hap := lt_of_lt_of_le ht ha
  have hbp := hap.trans_le hab
  have st := ξ_spec ht
  have sa := ξ_spec hap
  have sb := ξ_spec hbp
  have hta := ξ_strictMonoOn.monotoneOn ht hap ha
  have hab' := ξ_strictMonoOn.monotoneOn hap hbp hab
  have h := Hint_slope (G := fun y => y*Ip y) (b := ξ b)
    (κ := 4) (lo := ξ t) sb.1.1.le (Ip_G_continuousOn sb.1.2)
    (by norm_num) st.1.1.le
    (G_slope_of_Iprime (fun y hy => Ip_nonneg hy.1 (hy.2.trans_lt sb.1.2))
      (fun y y' hy hyy' hy'b => Ip_slope hy hyy' (hy'b.trans_lt sb.1.2)))
    (ξ a) (ξ b) hta hab' le_rfl
  change 4 * ξ t / 4 * (ξ b-ξ a) ≤ H (ξ b)-H (ξ a) at h
  rw [sb.2,sa.2] at h
  linarith

theorem inverse_lip {t a b : ℝ} (ht : 0 < t) (ha : t ≤ a) (hb : t ≤ b) :
    |ξ a-ξ b| ≤ |a-b|/ξ t := by
  have hp := (ξ_spec ht).1.1
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (ξ_strictMonoOn.monotoneOn
      (lt_of_lt_of_le ht ha) (lt_of_lt_of_le ht hb) h)),abs_of_nonpos (sub_nonpos.mpr h)]
    apply (le_div_iff₀ hp).2
    have hh := inverse_slope ht ha h
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (ξ_strictMonoOn.monotoneOn
      (lt_of_lt_of_le ht hb) (lt_of_lt_of_le ht ha) h)),abs_of_nonneg (sub_nonneg.mpr h)]
    apply (le_div_iff₀ hp).2
    have hh := inverse_slope ht hb h
    nlinarith

theorem profileBond_real {M : ℕ} (hM : 0 < M) (m : ℤ) :
    profileBond M m = ξ ((m:ℝ)/(M:ℝ))/2 := by
  unfold profileBond
  split_ifs with hm
  · have he : (m.toNat:ℤ) = m := Int.toNat_of_nonneg hm.le
    have he' : (m.toNat:ℝ) = (m:ℝ) := by exact_mod_cast he
    rw [he']
  · have hx : ¬ 0 < (m:ℝ)/(M:ℝ) := by
      have hmr : (m:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hm)
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hmr (by positivity))
    simp [ξ,hx]

/-- Uniformly anchored global estimate including the zero extension
at nonpositive indices. No global Lipschitz bound at the origin is needed. -/
theorem anchored_profile_lip {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℕ, 0 < M → ∀ k m : ℤ,
      t ≤ (k:ℝ)/(M:ℝ) →
      |profileBond M m-profileBond M k| ≤ L*|(m:ℝ)-k|/(M:ℝ) := by
  let L : ℝ := 1/(2*ξ (t/2))+1/t
  have ht2 : 0 < t/2 := by positivity
  have hx := (ξ_spec ht2).1.1
  refine ⟨L,by dsimp [L]; positivity,?_⟩
  intro M hM k m hk
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hcast : |(m:ℝ)/(M:ℝ)-(k:ℝ)/(M:ℝ)| =
      |(m:ℝ)-k|/(M:ℝ) := by rw [← sub_div,abs_div,abs_of_pos hm]
  by_cases h : t/2 ≤ (m:ℝ)/(M:ℝ)
  · rw [profileBond_real hM m,profileBond_real hM k,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := inverse_lip ht2 h (show t/2 ≤ (k:ℝ)/(M:ℝ) by linarith)
    rw [hcast] at hb
    have h1 := div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2)
    have h2 : (|(m:ℝ)-k|/(M:ℝ)/ξ (t/2))/2 =
        (1/(2*ξ (t/2)))*|(m:ℝ)-k|/(M:ℝ) := by ring
    rw [h2] at h1
    apply h1.trans
    apply div_le_div_of_nonneg_right _ hm.le
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    dsimp [L]
    linarith [show 0 ≤ 1/t by positivity]
  · have hgap : t/2 ≤ |(m:ℝ)-k|/(M:ℝ) := by
      rw [← hcast]
      have hh := le_abs_self ((k:ℝ)/(M:ℝ)-(m:ℝ)/(M:ℝ))
      rw [abs_sub_comm] at hh
      linarith
    have hb : |profileBond M m-profileBond M k| ≤ 1/4 := by
      have ha := profile_bounds M m
      have hb := profile_bounds M k
      exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
    apply hb.trans
    have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1/t by positivity)
    have he : (1/t)*(t/2) = 1/2 := by field_simp
    rw [he] at h1
    have h2 : (1/t)*(|(m:ℝ)-k|/(M:ℝ)) ≤ L*|(m:ℝ)-k|/(M:ℝ) := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [L]
      linarith [show 0 ≤ 1/(2*ξ (t/2)) by positivity]
    linarith

theorem first_moment_summable :
    Summable (fun n : ℤ => |(n:ℝ)| * ((1+|(n:ℝ)|)^5)⁻¹) := by
  have h : Summable (fun n : ℤ => ((1+1*|(n:ℝ)|)^4)⁻¹) :=
    summable_profile one_pos (by omega)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ h
  intro n
  simp only [one_mul]
  have hp : 0 < 1+|(n:ℝ)| := by positivity
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ (1+|(n:ℝ)|) 4]
  calc
    _ ≤ (1+|(n:ℝ)|) * (1+|(n:ℝ)|)^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end UniformLanczos.ProfileGlobalAnchoredLip20261129
#print axioms UniformLanczos.ProfileGlobalAnchoredLip20261129.inverse_slope
#print axioms UniformLanczos.ProfileGlobalAnchoredLip20261129.inverse_lip
#print axioms UniformLanczos.ProfileGlobalAnchoredLip20261129.profileBond_real
#print axioms UniformLanczos.ProfileGlobalAnchoredLip20261129.anchored_profile_lip
#print axioms UniformLanczos.ProfileGlobalAnchoredLip20261129.first_moment_summable
