import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Chapter 19. Complete elliptic integral in the modulus convention,
not the parameter convention. The actual integral is used throughout. -/
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace M15V641.Chapter19.Elliptic
noncomputable section
set_option maxHeartbeats 400000

def integrand (k x : ℝ) : ℝ := (Real.sqrt (1-k^2*(Real.sin x)^2))⁻¹

def K (k : ℝ) : ℝ := ∫ x in (0:ℝ)..(Real.pi/2), integrand k x

def complement (k : ℝ) := Real.sqrt (1-k^2)
def ratio (k : ℝ) := K (complement k) / K k

theorem radicand_pos (k x : ℝ) (hk : |k| < 1) :
    0 < 1-k^2*(Real.sin x)^2 := by
  have hk2 : k^2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg k]
  have hs : (Real.sin x)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
  calc 0 < 1-k^2 := by linarith
       _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hs)]

theorem integrand_pos (k x : ℝ) (hk : |k| < 1) : 0 < integrand k x :=
  inv_pos.mpr (Real.sqrt_pos.2 (radicand_pos k x hk))

theorem integrand_continuous (k : ℝ) (hk : |k| < 1) :
    Continuous (integrand k) := by
  unfold integrand
  exact (Continuous.sqrt (by fun_prop)).inv₀
    (fun x => (Real.sqrt_pos.2 (radicand_pos k x hk)).ne')

theorem K_zero : K 0 = Real.pi/2 := by
  simp [K,integrand,intervalIntegral.integral_const]

theorem integrand_mono {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l) (hl : l < 1) (x : ℝ) :
    integrand k x ≤ integrand l x := by
  have hl' : |l| < 1 := by rwa [abs_of_nonneg (hk.trans hkl)]
  have hk' : |k| < 1 := by rw [abs_of_nonneg hk]; linarith
  unfold integrand
  apply inv_anti₀ (Real.sqrt_pos.2 (radicand_pos l x hl'))
  apply Real.sqrt_le_sqrt
  have hsq : k^2 ≤ l^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (Real.sin x))]

theorem K_strictMono : StrictMonoOn K (Ico 0 1) := by
  intro k hk l hl hkl
  have hk' : |k| < 1 := by rw [abs_of_nonneg hk.1]; exact hk.2
  have hl' : |l| < 1 := by rw [abs_of_nonneg hl.1]; exact hl.2
  unfold K
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) (integrand_continuous k hk').continuousOn
    (integrand_continuous l hl').continuousOn
  · intro x _
    exact integrand_mono hk.1 hkl.le hl.2 x
  · refine ⟨Real.pi/2,⟨by positivity,le_rfl⟩,?_⟩
    unfold integrand
    rw [Real.sin_pi_div_two,one_pow,mul_one,mul_one]
    have hsq : k^2 < l^2 := by nlinarith [hk.1]
    have hpos : 0 < Real.sqrt (1-l^2) := by
      apply Real.sqrt_pos.2
      nlinarith [hl.1,hl.2]
    have hposk : 0 < Real.sqrt (1-k^2) := by apply Real.sqrt_pos.2; nlinarith [hk.1,hk.2]
    apply (inv_lt_inv₀ hposk hpos).2
    apply Real.sqrt_lt_sqrt (by nlinarith [hl.1,hl.2])
    nlinarith

theorem K_pos (k : ℝ) (hk : k ∈ Ico (0:ℝ) 1) : 0 < K k := by
  have h : K 0 ≤ K k := K_strictMono.monotoneOn ⟨le_rfl,by norm_num⟩ hk hk.1
  rw [K_zero] at h
  linarith [Real.pi_pos]

theorem integrand_bound {r k : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hk : |k| ≤ r) (x : ℝ) : ‖integrand k x‖ ≤ (Real.sqrt (1-r^2))⁻¹ := by
  have hk' : |k| < 1 := hk.trans_lt hr'
  rw [Real.norm_eq_abs, abs_of_pos (integrand_pos k x hk')]
  unfold integrand
  apply inv_anti₀ (Real.sqrt_pos.2 (by nlinarith [hr,hr']))
  apply Real.sqrt_le_sqrt
  have hsq : k^2 ≤ r^2 := by rw [← sq_abs]; nlinarith [abs_nonneg k]
  have hs : (Real.sin x)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
  nlinarith [mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hs)]

theorem K_continuousAt (k : ℝ) (hk : |k| < 1) : ContinuousAt K k := by
  let r := (|k|+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; linarith
  have hkr : |k| < r := by dsimp [r]; linarith
  have hN : ∀ᶠ l in 𝓝 k, |l| < r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hkr
  unfold K
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => (Real.sqrt (1-r^2))⁻¹)
  · filter_upwards [hN] with l hl
    exact (integrand_continuous l (hl.trans hr')).aestronglyMeasurable
  · filter_upwards [hN] with l hl
    exact Filter.Eventually.of_forall (fun x _ => integrand_bound hr hr' hl.le x)
  · exact intervalIntegrable_const
  · filter_upwards with x
    intro _
    unfold integrand
    exact (Continuous.continuousAt (by fun_prop : Continuous (fun l : ℝ =>
      Real.sqrt (1-l^2*(Real.sin x)^2)))).inv₀
      (Real.sqrt_pos.2 (radicand_pos k x hk)).ne'

theorem complement_mem {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : complement k ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < 1-k^2 := by nlinarith [hk.1,hk.2]
  refine ⟨Real.sqrt_pos.2 hp,?_⟩
  have hh := Real.sq_sqrt hp.le
  have hn := Real.sqrt_nonneg (1-k^2)
  unfold complement
  nlinarith [hk.1]

theorem complement_involutive {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    complement (complement k) = k := by
  have hp : 0 ≤ 1-k^2 := by nlinarith [hk.1,hk.2]
  unfold complement
  rw [Real.sq_sqrt hp,show 1-(1-k^2) = k^2 by ring,Real.sqrt_sq hk.1.le]

theorem complement_strictAnti : StrictAntiOn complement (Ioo 0 1) := by
  intro k hk l hl hkl
  unfold complement
  apply Real.sqrt_lt_sqrt (by nlinarith [hl.1,hl.2])
  nlinarith [hk.1]

theorem ratio_pos {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : 0 < ratio k :=
  div_pos (K_pos _ ⟨(complement_mem hk).1.le,(complement_mem hk).2⟩)
    (K_pos _ ⟨hk.1.le,hk.2⟩)

theorem ratio_strictAnti : StrictAntiOn ratio (Ioo 0 1) := by
  intro k hk l hl hkl
  have hc := complement_strictAnti hk hl hkl
  have h1 := K_strictMono (show complement l ∈ Ico 0 1 from ⟨(complement_mem hl).1.le,(complement_mem hl).2⟩)
    (show complement k ∈ Ico 0 1 from ⟨(complement_mem hk).1.le,(complement_mem hk).2⟩) hc
  have h2 := K_strictMono (show k ∈ Ico 0 1 from ⟨hk.1.le,hk.2⟩)
    (show l ∈ Ico 0 1 from ⟨hl.1.le,hl.2⟩) hkl
  have hpk := K_pos k ⟨hk.1.le,hk.2⟩
  have hpl := K_pos l ⟨hl.1.le,hl.2⟩
  have hpcl := K_pos (complement l) ⟨(complement_mem hl).1.le,(complement_mem hl).2⟩
  unfold ratio
  apply (div_lt_div_iff₀ hpl hpk).2
  exact lt_trans (mul_lt_mul_of_pos_left h2 hpcl)
    (mul_lt_mul_of_pos_right h1 hpl) -- adjusted below

theorem ratio_continuousOn : ContinuousOn ratio (Ioo 0 1) := by
  intro k hk
  have hc : ContinuousAt complement k := by unfold complement; fun_prop
  have hk' : |k| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  have hl := complement_mem hk
  have hl' : |complement k| < 1 := by rw [abs_of_pos hl.1]; exact hl.2
  exact (((K_continuousAt _ hl').comp hc).div (K_continuousAt k hk')
    (K_pos _ ⟨hk.1.le,hk.2⟩).ne').continuousWithinAt

theorem ratio_reciprocal {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    ratio (complement k) = (ratio k)⁻¹ := by
  unfold ratio
  rw [complement_involutive hk,inv_div]

theorem K_reflected (k : ℝ) :
    K k = ∫ x in (0:ℝ)..(Real.pi/2), integrand k (Real.pi/2-x) := by
  rw [K,intervalIntegral.integral_comp_sub_left]
  simp

theorem K_lower_log (δ : ℝ) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    (1/2)*Real.log (1/δ) ≤ K (complement δ) := by
  let k := complement δ
  have hk := complement_mem hδ
  have hk' : |k| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  have hksq : k^2=1-δ^2 := Real.sq_sqrt (by nlinarith [hδ.1,hδ.2])
  have hπ : 1 ≤ Real.pi/2 := by simpa only [Real.sin_pi_div_two] using Real.sin_le (show 0 ≤ Real.pi/2 by positivity)
  have hcont : Continuous (fun x : ℝ => integrand k (Real.pi/2-x)) :=
    (integrand_continuous k hk').comp (by fun_prop)
  have hbound (x : ℝ) (hx : x ∈ Icc δ 1) :
      (2*x)⁻¹ ≤ integrand k (Real.pi/2-x) := by
    have hx0 : 0 < x := hδ.1.trans_le hx.1
    have hxπ : x ≤ Real.pi/2 := hx.2.trans hπ
    have hs0 : 0 ≤ Real.sin x := (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])).le
    have hs1 := Real.sin_le hx0.le
    have hsq : (Real.sin x)^2 ≤ x^2 := by nlinarith
    have hδx : δ^2 ≤ x^2 := by nlinarith [hδ.1,hx.1]
    have hrad : 1-k^2*(Real.sin (Real.pi/2-x))^2 ≤ (2*x)^2 := by
      rw [Real.sin_pi_div_two_sub,hksq]
      nlinarith [Real.sin_sq_add_cos_sq x,
        mul_nonneg (sq_nonneg δ) (sq_nonneg (Real.sin x))]
    have hp := Real.sqrt_pos.2 (radicand_pos k (Real.pi/2-x) hk')
    unfold integrand
    apply inv_anti₀ hp
    have hR := Real.sqrt_le_sqrt hrad
    rw [Real.sqrt_sq (by positivity)] at hR
    exact hR
  have hlow : (∫ x in δ..1, (2*x)⁻¹) ≤ ∫ x in δ..1, integrand k (Real.pi/2-x) := by
    have hcont' : ContinuousOn (fun x : ℝ => (2*x)⁻¹) (Icc δ 1) :=
      (show ContinuousOn (fun x : ℝ => 2*x) (Icc δ 1) by fun_prop).inv₀
        (fun x hx => mul_ne_zero (by norm_num) (hδ.1.trans_le hx.1).ne')
    exact intervalIntegral.integral_mono_on hδ.2.le
      (hcont'.intervalIntegrable_of_Icc hδ.2.le) (hcont.intervalIntegrable _ _) hbound
  have hhi : (∫ x in δ..1, integrand k (Real.pi/2-x)) ≤
      ∫ x in (0:ℝ)..(Real.pi/2), integrand k (Real.pi/2-x) :=
    intervalIntegral.integral_mono_interval hδ.1.le hδ.2.le hπ
      (Filter.Eventually.of_forall (fun x => (integrand_pos k _ hk').le)) (hcont.intervalIntegrable _ _)
  rw [← K_reflected] at hhi
  have he : (∫ x in δ..1, (2*x)⁻¹) = (1/2)*Real.log (1/δ) := by
    simp_rw [mul_inv,show (2:ℝ)⁻¹=1/2 by norm_num]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hδ.1 (by norm_num)]
  rw [← he]
  exact hlow.trans hhi

theorem K_unbounded (M : ℝ) : ∃ k ∈ Ioo (0:ℝ) 1, M < K k := by
  let δ := Real.exp (-2*(|M|+1))
  have hδ : δ ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith [abs_nonneg M])⟩
  refine ⟨complement δ,complement_mem hδ,?_⟩
  have he := K_lower_log δ hδ
  have hlog : Real.log (1/δ) = 2*(|M|+1) := by
    unfold δ
    rw [one_div,Real.log_inv,Real.log_exp]
    ring
  rw [hlog] at he
  linarith [le_abs_self M]

theorem K_tendsto_one : Tendsto K (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨k,hk,hM⟩ := K_unbounded M
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds hk.2)] with x hx hx'
  exact hM.le.trans (K_strictMono.monotoneOn ⟨hk.1.le,hk.2⟩
    ⟨by linarith [hk.1,show k<x from hx'],hx⟩ hx'.le)

theorem ratio_unbounded (M : ℝ) : ∃ k ∈ Ioo (0:ℝ) 1, M < ratio k := by
  have hK := K_pos (1/2) (by norm_num)
  obtain ⟨l,hl,hMl⟩ := K_unbounded (max 0 M*K (1/2))
  let v := max l (complement (1/2))
  have hc := complement_mem (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)
  have hv : v ∈ Ioo (0:ℝ) 1 := ⟨hl.1.trans_le (le_max_left _ _),max_lt hl.2 hc.2⟩
  have hKv : max 0 M*K (1/2) < K v := hMl.trans_le
    (K_strictMono.monotoneOn ⟨hl.1.le,hl.2⟩ ⟨hv.1.le,hv.2⟩ (le_max_left _ _))
  let k := complement v
  have hk := complement_mem hv
  have hkv : k ≤ 1/2 := by
    have hh := complement_strictAnti.antitoneOn hc hv (le_max_right _ _)
    rwa [complement_involutive (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)] at hh
  have hKk := K_pos k ⟨hk.1.le,hk.2⟩
  have hKcomp : K k ≤ K (1/2) := K_strictMono.monotoneOn ⟨hk.1.le,hk.2⟩ (by norm_num) hkv
  refine ⟨k,hk,?_⟩
  unfold ratio
  rw [show complement k = v from complement_involutive hv]
  apply (lt_div_iff₀ hKk).2
  calc M * K k ≤ max 0 M * K (1/2) :=
    mul_le_mul (le_max_right _ _) hKcomp hKk.le (le_max_left _ _)
       _ < K v := hKv

theorem ratio_surjective (y : ℝ) (hy : 0 < y) : ∃ k ∈ Ioo (0:ℝ) 1, ratio k = y := by
  obtain ⟨k,hk,hbig⟩ := ratio_unbounded (max y y⁻¹)
  have ha : y < ratio k := (le_max_left _ _).trans_lt hbig
  have hb : y⁻¹ < ratio k := (le_max_right _ _).trans_lt hbig
  have hlow : ratio (complement k) < y := by
    rw [ratio_reciprocal hk]
    exact (inv_lt_comm₀ (ratio_pos hk) hy).2 hb
  have hm : y ∈ Icc (ratio (complement k)) (ratio k) := ⟨hlow.le,ha.le⟩
  exact (isPreconnected_Ioo.intermediate_value (complement_mem hk) hk ratio_continuousOn) hm

/-- The actual K-ratio maps the open modulus interval bijectively onto the
positive imaginary coordinate. The theta identification is a separate step. -/
theorem ratio_existsUnique (y : ℝ) (hy : 0 < y) : ∃! k : ℝ, k ∈ Ioo 0 1 ∧ ratio k = y := by
  obtain ⟨k,hk,h⟩ := ratio_surjective y hy
  exact ⟨k,⟨hk,h⟩,fun l hl => ratio_strictAnti.injOn hl.1 hk (hl.2.trans h.symm)⟩

theorem ratio_tendsto_one : Tendsto ratio (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hc : Tendsto complement (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h : ContinuousAt complement 1 := by unfold complement; fun_prop
    have h0 : complement 1 = 0 := by simp [complement]
    rw [← h0]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun x => K (complement x)) (𝓝[<] (1:ℝ)) (𝓝 (K 0)) :=
    (K_continuousAt 0 (by norm_num)).tendsto.comp hc
  exact hk.div_atTop K_tendsto_one


end
end M15V641.Chapter19.Elliptic

#print axioms M15V641.Chapter19.Elliptic.integrand
#print axioms M15V641.Chapter19.Elliptic.K
#print axioms M15V641.Chapter19.Elliptic.complement
#print axioms M15V641.Chapter19.Elliptic.ratio
#print axioms M15V641.Chapter19.Elliptic.radicand_pos
#print axioms M15V641.Chapter19.Elliptic.integrand_pos
#print axioms M15V641.Chapter19.Elliptic.integrand_continuous
#print axioms M15V641.Chapter19.Elliptic.K_zero
#print axioms M15V641.Chapter19.Elliptic.integrand_mono
#print axioms M15V641.Chapter19.Elliptic.K_strictMono
#print axioms M15V641.Chapter19.Elliptic.K_pos
#print axioms M15V641.Chapter19.Elliptic.integrand_bound
#print axioms M15V641.Chapter19.Elliptic.K_continuousAt
#print axioms M15V641.Chapter19.Elliptic.complement_mem
#print axioms M15V641.Chapter19.Elliptic.complement_involutive
#print axioms M15V641.Chapter19.Elliptic.complement_strictAnti
#print axioms M15V641.Chapter19.Elliptic.ratio_pos
#print axioms M15V641.Chapter19.Elliptic.ratio_strictAnti
#print axioms M15V641.Chapter19.Elliptic.ratio_continuousOn
#print axioms M15V641.Chapter19.Elliptic.ratio_reciprocal
#print axioms M15V641.Chapter19.Elliptic.K_reflected
#print axioms M15V641.Chapter19.Elliptic.K_lower_log
#print axioms M15V641.Chapter19.Elliptic.K_unbounded
#print axioms M15V641.Chapter19.Elliptic.K_tendsto_one
#print axioms M15V641.Chapter19.Elliptic.ratio_unbounded
#print axioms M15V641.Chapter19.Elliptic.ratio_surjective
#print axioms M15V641.Chapter19.Elliptic.ratio_existsUnique
#print axioms M15V641.Chapter19.Elliptic.ratio_tendsto_one
