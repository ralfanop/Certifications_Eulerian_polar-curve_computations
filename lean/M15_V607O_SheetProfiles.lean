import M15_V607O_SheetRescaling

/-! The exact profiles on shifted rays converge to the common Volterra
geometry for every fixed integer deck transformation. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

theorem sheetScaledCoordinate_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (s : ℝ) :
    Tendsto (fun x => sheetScaledCoordinate hk n y x s) atTop (𝓝 (fixedScale s:ℂ)) := by
  let g := scaledGenerator k hk.le n
  have h := (joint_distance_normalized hk hn (abs_nonneg y)).comp (tailFilter_fixed y)
  simp only [Function.comp_def,hy,mul_one] at h
  have h' := (h.comp (sheetScaledPoint_atTop g s)).mul_const (fixedScale s:ℂ)
  simp only [one_mul] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  let t := sheetScaledPoint g x s
  have hd : (g.distance x:ℂ)≠0 := by exact_mod_cast (hx.trans_le (g.distance_ge hx.le)).ne'
  have hs : (fixedScale s:ℂ)≠0 := by exact_mod_cast (fixedScale_pos s).ne'
  change continuedDistance k hk.le n t y/(g.distance t:ℂ)*(fixedScale s:ℂ)=
    continuedDistance k hk.le n t y/(g.distance x:ℂ)
  rw [sheetScaledPoint_distance,Complex.ofReal_mul]
  field_simp [hd,hs] <;> ring

theorem sheetScaledJacobian_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (s : ℝ) :
    Tendsto (fun x => sheetScaledJacobian hk n y x s) atTop (𝓝 1) := by
  let g := scaledGenerator k hk.le n
  have h := Jplus_shift_ratio hk hn y
  change Tendsto _ atTop (𝓝 (phase k n y)) at h
  rw [hy] at h
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn |y|
  apply (h.comp (sheetScaledPoint_atTop g s)).congr'
  filter_upwards [(sheetScaledPoint_atTop g s).eventually (eventually_ge_atTop R)] with x hx
  let t := sheetScaledPoint g x s
  have houter : (t:ℂ) ∈ outer k n := lt_of_lt_of_le (by norm_num)
    (hreg t (by simpa using hx) (by simp)).2.1
  change Jplus k n (shifted y t)/Jplus k n (t:ℂ)=_
  rw [Jplus_real k hk.le n (hR.trans_le hx) houter]
  rfl

theorem sheetScaledPotential_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) (s : ℝ) :
    Tendsto (fun x => sheetScaledPotential hk n c y x s) atTop (𝓝 (inverseFourth k n c)) := by
  apply ((ray_weight_limit hk hn c hy).comp (sheetScaledPoint_atTop (scaledGenerator k hk.le n) s)).congr
  intro x
  unfold sheetScaledPotential sheetScaledJacobian
  dsimp only [Function.comp_apply]
  ring

theorem sheetScaledPhase_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) {s v : ℝ} (hs : 1≤s) (hv : 1≤v) :
    Tendsto (fun x => sheetScaledPhase hk n y x s v) atTop (𝓝 (fixedPhase s v)) := by
  by_cases h : s<v
  · have h' := (((sheetScaledCoordinate_limit hk hn hy v).sub
      (sheetScaledCoordinate_limit hk hn hy s)).const_mul (-2:ℂ)).cexp
    simpa only [sheetScaledPhase,if_pos h,fixedPhase,fixedScale_eq hs,fixedScale_eq hv,
      Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_ofNat] using h'
  · simpa only [sheetScaledPhase,fixedPhase,if_neg h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0))

theorem sheetScaledKernel_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) {s v : ℝ} (hs : 1≤s) (hv : 1≤v) :
    Tendsto (fun x => sheetScaledKernel hk n y x s v) atTop (𝓝 (fixedKernel s v)) :=
  (sheetScaledPhase_limit hk hn hy hs hv).mul_const _

theorem sheetScaledWeight_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    {y : ℝ} (hy : phase k n y=1) (v : ℝ) :
    Tendsto (fun x => sheetScaledWeight hk n y x v) atTop (𝓝 (fixedWeight v)) := by
  simpa only [sheetScaledWeight,mul_one] using
    (sheetScaledJacobian_limit hk hn hy v).const_mul (fixedWeight v)

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {y x : ℝ} {hk : 0<k}
variable (d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)))

theorem sheetScaledPhase_regular (hx : 0<x) (hd : d.R≤x) :
    StronglyMeasurable (fun p : ℝ×ℝ => sheetScaledPhase hk n y x p.1 p.2) ∧
      ∀ s v, ‖sheetScaledPhase hk n y x s v‖≤1 := by
  let g := scaledGenerator k hk.le n
  have ht := fun s => hd.trans (sheetScaledPoint_ge g hx.le s)
  have hc : Continuous (sheetScaledPoint g x) :=
    g.U_cont.comp (continuous_const.mul fixedScale_cont)
  have hcoord : Continuous (sheetScaledCoordinate hk n y x) := by
    have he : sheetScaledCoordinate hk n y x=fun s => d.coordinate (sheetScaledPoint g x s)/(g.distance x:ℂ) := by
      funext s
      rw [d.coordinate_exact (ht s)]
      rfl
    rw [he]
    exact (d.coordinate_cont.comp hc).div_const _
  refine ⟨?_,fun s v => ?_⟩
  · have h : Continuous (fun p : ℝ×ℝ => Complex.exp
        (-2*(sheetScaledCoordinate hk n y x p.2-sheetScaledCoordinate hk n y x p.1))) :=
      (continuous_const.mul ((hcoord.comp continuous_snd).sub (hcoord.comp continuous_fst))).cexp
    exact h.stronglyMeasurable.indicator (measurableSet_lt measurable_fst measurable_snd)
  by_cases h : s<v
  · let t := sheetScaledPoint g x s
    let u := sheetScaledPoint g x v
    have htu : t≤u := g.U_strictMono.monotone (mul_le_mul_of_nonneg_left
      (max_le_max_left _ h.le) (hx.trans_le (g.distance_ge hx.le)).le)
    have he : sheetScaledPhase hk n y x s v=d.riccatiPhase t u := by
      rw [sheetScaledPhase,if_pos h,riccatiPhase,d.coordinate_exact (ht s),d.coordinate_exact (ht v)]
      congr 1
      unfold sheetScaledCoordinate
      dsimp only
      rw [mul_assoc (2:ℂ) I,← mul_div_assoc I I,I_mul_I]
      ring
    rw [he]
    exact d.riccatiPhase_bound t u htu
  · simp [sheetScaledPhase,h]

theorem sheetScaledKernel_regular (hx : 0<x) (hd : d.R≤x) :
    StronglyMeasurable (fun p : ℝ×ℝ => sheetScaledKernel hk n y x p.1 p.2) ∧
      ∀ s v, ‖sheetScaledKernel hk n y x s v‖≤1 := by
  obtain ⟨hm,hb⟩ := d.sheetScaledPhase_regular hx hd
  refine ⟨hm.mul (((Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_fst)).measurable.div
      (Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_snd)).measurable).stronglyMeasurable.pow 3),fun s v => ?_⟩
  by_cases h : s<v
  · rw [sheetScaledKernel,norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (fixedScale_pos s).le,Real.norm_of_nonneg (fixedScale_pos v).le]
    exact (mul_le_mul (hb s v)
      (pow_le_one₀ (div_nonneg (fixedScale_pos s).le (fixedScale_pos v).le)
      ((div_le_one (fixedScale_pos v)).mpr (max_le_max_left _ h.le))) (pow_nonneg (div_nonneg (fixedScale_pos s).le (fixedScale_pos v).le) _) zero_le_one).trans_eq (by norm_num)
  · simp [sheetScaledKernel,sheetScaledPhase,h]

theorem sheetScaledProfiles_meas (hx : 0<x) (hd : d.R≤x) :
    StronglyMeasurable (sheetScaledWeight hk n y x) ∧
    StronglyMeasurable (sheetScaledPotential hk n c y x) := by
  let g := scaledGenerator k hk.le n
  have ht := fun s => hd.trans (sheetScaledPoint_ge g hx.le s)
  have hc : Continuous (sheetScaledPoint g x) :=
    g.U_cont.comp (continuous_const.mul fixedScale_cont)
  have hj : Continuous (sheetScaledJacobian hk n y x) := by
    have he : sheetScaledJacobian hk n y x=fun s => d.jac (sheetScaledPoint g x s)/(g.D (sheetScaledPoint g x s):ℂ) := by
      funext s
      unfold sheetScaledJacobian jac rayJac
      dsimp only
      rw [max_eq_right (ht s)]
    rw [he]
    exact ((rayJac_cont k n y d.R (fun _ hx => d.ray_outer hx)).comp hc).div
      (Complex.continuous_ofReal.comp (g.D_cont.comp hc)) (fun s => by exact_mod_cast (g.D_pos _).ne')
  refine ⟨fixedWeight_meas.mul hj.stronglyMeasurable,?_⟩
  have hp : Continuous (sheetScaledPotential hk n c y x) := by
    have he : sheetScaledPotential hk n c y x=fun s =>
        (g.distance (sheetScaledPoint g x s):ℂ)^4*
          (d.weight (sheetScaledPoint g x s)/(g.D (sheetScaledPoint g x s):ℂ)) := by
      funext s
      unfold sheetScaledPotential sheetScaledJacobian
      dsimp only
      rw [d.weight_exact (ht s)]
      ring
    rw [he]
    exact ((Complex.continuous_ofReal.comp (g.distance_cont.comp hc)).pow 4).mul
      ((d.weight_cont.comp hc).div (Complex.continuous_ofReal.comp (g.D_cont.comp hc))
        (fun s => by exact_mod_cast (g.D_pos _).ne'))
  exact hp.stronglyMeasurable

end RayData
end M15.Normalized.ComplexGeometry
