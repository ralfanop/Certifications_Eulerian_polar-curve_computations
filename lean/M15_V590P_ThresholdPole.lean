import M15_V590P_ThresholdImpedance

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

theorem laplaceCross_eventually_ne (base : Profile) (σ : ℝ) (c : ℂ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), laplaceCross base σ c r ≠ 0 := by
  filter_upwards [(laplaceCross_linear base σ c).eventually_ne (by norm_num : (-1:ℂ) ≠ 0)] with r h
  intro he
  exact h (by simp [he])

theorem even_threshold_B_linear (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 ≠ 0) (hb : laplaceB base σ c 0 = 0) :
    Tendsto (fun r : ℝ => laplaceB base σ c r/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (-1/laplaceA base σ c 0)) := by
  apply ((laplaceCross_linear base σ c).div_const (laplaceA base σ c 0)).congr
  intro r
  simp [laplaceCross,hb]
  by_cases hr : (r:ℂ)=0
  · simp [hr]
  · field_simp [ha,hr]; ring

theorem odd_threshold_A_linear (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 = 0) (hb : laplaceB base σ c 0 ≠ 0) :
    Tendsto (fun r : ℝ => laplaceA base σ c r/(r:ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 (1/laplaceB base σ c 0)) := by
  have h := (laplaceCross_linear base σ c).neg.div_const (laplaceB base σ c 0)
  rw [neg_neg] at h
  apply h.congr
  intro r
  simp [laplaceCross,ha]
  by_cases hr : (r:ℂ)=0
  · simp [hr]
  · field_simp [hb,hr]
    ring

theorem even_threshold_B_eventually_ne (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 ≠ 0) (hb : laplaceB base σ c 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), laplaceB base σ c r ≠ 0 := by
  filter_upwards [(even_threshold_B_linear base σ c ha hb).eventually_ne (div_ne_zero (by norm_num) ha)] with r h
  intro he
  exact h (by simp [he])

theorem odd_threshold_A_eventually_ne (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 = 0) (hb : laplaceB base σ c 0 ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), laplaceA base σ c r ≠ 0 := by
  filter_upwards [(odd_threshold_A_linear base σ c ha hb).eventually_ne (div_ne_zero one_ne_zero hb)] with r h
  intro he
  exact h (by simp [he])

theorem center_eventually_regular (base : Profile) (σ : ℝ) (c : ℂ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), laplaceA base σ c r ≠ 0 ∧ laplaceB base σ c r ≠ 0 := by
  rcases laplace_center_nonzero_state base σ c with ha|hb
  · by_cases hb : laplaceB base σ c 0 = 0
    · exact (laplaceA_eventually_ne base σ c ha).and (even_threshold_B_eventually_ne base σ c ha hb)
    · exact (laplaceA_eventually_ne base σ c ha).and (laplaceB_eventually_ne base σ c hb)
  · by_cases ha : laplaceA base σ c 0 = 0
    · exact (odd_threshold_A_eventually_ne base σ c ha hb).and (laplaceB_eventually_ne base σ c hb)
    · exact (laplaceA_eventually_ne base σ c ha).and (laplaceB_eventually_ne base σ c hb)

theorem even_threshold_residue (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 ≠ 0) (hb : laplaceB base σ c 0 = 0) :
    Tendsto (fun r : ℝ => (r:ℂ)*laplaceAdmittance base σ c r)
      (𝓝[>] (0:ℝ)) (𝓝 (-(laplaceA base σ c 0)^2)) := by
  have h := ((laplaceA_cont base σ c).continuousAt (x:=0)).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h' := h.div (even_threshold_B_linear base σ c ha hb) (div_ne_zero (by norm_num) ha)
  rw [show laplaceA base σ c 0/(-1/laplaceA base σ c 0)= -(laplaceA base σ c 0)^2 by
    field_simp [ha]; ring] at h'
  apply h'.congr
  intro r
  simp [laplaceAdmittance,div_div_eq_mul_div,mul_comm,mul_div_assoc]

theorem odd_threshold_residue (base : Profile) (σ : ℝ) (c : ℂ)
    (ha : laplaceA base σ c 0 = 0) (hb : laplaceB base σ c 0 ≠ 0) :
    Tendsto (fun r : ℝ => (r:ℂ)*laplaceImpedance base σ c r)
      (𝓝[>] (0:ℝ)) (𝓝 ((laplaceB base σ c 0)^2)) := by
  have h := ((laplaceB_cont base σ c).continuousAt (x:=0)).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h' := h.div (odd_threshold_A_linear base σ c ha hb) (div_ne_zero one_ne_zero hb)
  rw [show laplaceB base σ c 0/(1/laplaceB base σ c 0)= (laplaceB base σ c 0)^2 by
    field_simp [hb]; ring] at h'
  apply h'.congr
  intro r
  simp [laplaceImpedance,div_div_eq_mul_div,mul_comm,mul_div_assoc]

end M15.Threshold
