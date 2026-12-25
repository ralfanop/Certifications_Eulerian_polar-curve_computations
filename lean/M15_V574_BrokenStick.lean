import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A uniform break of a unit stick, the exact ratio law, and the rotated
Eulerian lens. The volume is the cylindrical integral (not a formal
three-dimensional change-of-variables theorem). -/
set_option linter.unnecessarySeqFocus false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace M15.BrokenStick

def imbalance (u : ℝ) : ℝ := |2*u-1|
def radius (u : ℝ) : ℝ := Real.sqrt (imbalance u)
def short (u : ℝ) : ℝ := min u (1-u)
def long (u : ℝ) : ℝ := max u (1-u)
def ratio (u : ℝ) : ℝ := short u / long u
def thickness (r : ℝ) : ℝ := (1-r^2)/(1+r^2)
def transform (s : ℝ) : ℝ := (1-s)/(1+s)

theorem imbalance_nonneg (u : ℝ) : 0 ≤ imbalance u := abs_nonneg _
theorem imbalance_le_one {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : imbalance u ≤ 1 := by
  unfold imbalance
  apply abs_le.mpr
  constructor <;> linarith [hu.1,hu.2]
theorem imbalance_symm (u : ℝ) : imbalance (1-u) = imbalance u := by
  unfold imbalance
  rw [show 2*(1-u)-1 = -(2*u-1) by ring,abs_neg]
theorem imbalance_eq_zero (u : ℝ) : imbalance u = 0 ↔ u=1/2 := by
  unfold imbalance
  rw [abs_eq_zero]
  constructor <;> intro h <;> linarith
theorem radius_nonneg (u : ℝ) : 0 ≤ radius u := Real.sqrt_nonneg _
theorem radius_sq (u : ℝ) : radius u ^ 2 = imbalance u := Real.sq_sqrt (imbalance_nonneg _)
theorem radius_le_one {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : radius u ≤ 1 := by
  nlinarith [radius_nonneg u,radius_sq u,imbalance_le_one hu]
theorem radius_symm (u : ℝ) : radius (1-u) = radius u := by simp [radius,imbalance_symm]
theorem short_long_sum (u : ℝ) : short u + long u = 1 := by
  simp [short,long,min_add_max]
theorem long_ge_half (u : ℝ) : 1/2 ≤ long u := by
  unfold long
  have h₁ := le_max_left u (1-u)
  have h₂ := le_max_right u (1-u)
  linarith
theorem long_pos (u : ℝ) : 0 < long u := lt_of_lt_of_le (by norm_num) (long_ge_half u)
theorem short_nonneg {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ short u := by
  unfold short
  exact le_min hu.1 (sub_nonneg.mpr hu.2)
theorem short_le_long (u : ℝ) : short u ≤ long u :=
  (min_le_left _ _).trans (le_max_left _ _)
theorem short_closed (u : ℝ) : short u = (1-imbalance u)/2 := by
  unfold short imbalance
  by_cases h : u ≤ 1-u
  · rw [min_eq_left h,abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h),abs_of_nonneg (by linarith)]
    ring
theorem long_closed (u : ℝ) : long u = (1+imbalance u)/2 := by
  linarith [short_closed u,short_long_sum u]
theorem ratio_transform (u : ℝ) : ratio u = transform (imbalance u) := by
  unfold ratio transform
  rw [short_closed,long_closed]
  field_simp [show 1 + imbalance u ≠ 0 by linarith [imbalance_nonneg u]]
theorem ratio_lens (u : ℝ) : ratio u = thickness (radius u) := by
  rw [ratio_transform,thickness,radius_sq,transform]
theorem ratio_nonneg {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ ratio u :=
  div_nonneg (short_nonneg hu) (long_pos u).le
theorem ratio_le_one (u : ℝ) : ratio u ≤ 1 :=
  (div_le_one (long_pos u)).mpr (short_le_long u)
theorem ratio_symm (u : ℝ) : ratio (1-u) = ratio u := by simp [ratio_transform,imbalance_symm]
theorem ratio_zero : ratio 0 = 0 := by norm_num [ratio,short,long]
theorem ratio_one : ratio 1 = 0 := by norm_num [ratio,short,long]
theorem ratio_mid : ratio (1/2) = 1 := by norm_num [ratio,short,long]
theorem ratio_eq_one (u : ℝ) : ratio u = 1 ↔ u = 1/2 := by
  rw [ratio_transform,transform,div_eq_iff (by linarith [imbalance_nonneg u])]
  constructor
  · intro h
    apply (imbalance_eq_zero u).mp
    linarith
  · intro h
    rw [(imbalance_eq_zero u).mpr h]
    norm_num
theorem ratio_continuous : Continuous ratio :=
  (continuous_id.min (continuous_const.sub continuous_id)).div
    (continuous_id.max (continuous_const.sub continuous_id)) (fun u => (long_pos u).ne')
theorem ratio_left {u : ℝ} (h : u ≤ 1/2) : ratio u = u/(1-u) := by
  unfold ratio short long
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]
theorem ratio_right {u : ℝ} (h : 1/2 ≤ u) : ratio u = (1-u)/u := by
  unfold ratio short long
  rw [min_eq_right (by linarith),max_eq_left (by linarith)]

theorem imbalance_sublevel_set {s : ℝ} (_hs : 0 ≤ s) (hs' : s ≤ 1) :
    {u ∈ Icc (0:ℝ) 1 | imbalance u ≤ s} = Icc ((1-s)/2) ((1+s)/2) := by
  ext u
  simp only [mem_setOf_eq,mem_Icc,imbalance,abs_le]
  constructor
  · rintro ⟨⟨_,_⟩,h₁,h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
theorem uniform_mass : volume (Icc (0:ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
theorem imbalance_uniform {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    volume {u ∈ Icc (0:ℝ) 1 | imbalance u ≤ s} = ENNReal.ofReal s := by
  rw [imbalance_sublevel_set hs hs',Real.volume_Icc]
  congr 1
  ring
theorem radius_sq_uniform {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    volume {u ∈ Icc (0:ℝ) 1 | radius u^2 ≤ s} = ENNReal.ofReal s := by
  simp_rw [radius_sq]
  exact imbalance_uniform hs hs'
theorem radius_sublevel_set {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    {u ∈ Icc (0:ℝ) 1 | radius u ≤ s} = Icc ((1-s^2)/2) ((1+s^2)/2) := by
  rw [← imbalance_sublevel_set (sq_nonneg s) (by nlinarith)]
  ext u
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨hu,by nlinarith [radius_nonneg u,radius_sq u]⟩
  · rintro ⟨hu,h⟩
    exact ⟨hu,by nlinarith [radius_nonneg u,radius_sq u]⟩
theorem radius_cdf {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    volume {u ∈ Icc (0:ℝ) 1 | radius u ≤ s} = ENNReal.ofReal (s^2) := by
  rw [radius_sublevel_set hs hs',Real.volume_Icc]
  congr 1
  ring
theorem radius_density (s : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by
  convert (hasDerivAt_id s).pow 2 using 1 <;> simp

theorem transform_nonneg {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ transform s := div_nonneg (sub_nonneg.mpr hs') (by linarith)
theorem transform_le_one {s : ℝ} (hs : 0 ≤ s) : transform s ≤ 1 := by
  unfold transform
  apply (div_le_one (by linarith)).mpr
  linarith
theorem transform_involutive {s : ℝ} (hs : 0 ≤ s) : transform (transform s) = s := by
  have h : (1+s) ≠ 0 := by linarith
  unfold transform
  field_simp
  <;> ring
theorem ratio_superlevel_iff {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    s ≤ ratio u ↔ imbalance u ≤ transform s := by
  rw [ratio_transform,transform, transform]
  rw [le_div_iff₀ (by linarith [imbalance_nonneg u]),le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith
theorem ratio_survival {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    volume {u ∈ Icc (0:ℝ) 1 | s ≤ ratio u} = ENNReal.ofReal (transform s) := by
  simp_rw [ratio_superlevel_iff hs]
  exact imbalance_uniform (transform_nonneg hs hs') (transform_le_one hs)

theorem left_deriv : HasDerivWithinAt ratio 4 (Iic (1/2:ℝ)) (1/2:ℝ) := by
  have h := (hasDerivAt_id (1/2:ℝ)).div ((hasDerivAt_const (1/2:ℝ) (1:ℝ)).sub
    (hasDerivAt_id (1/2:ℝ))) (by norm_num)
  have h' : HasDerivAt (fun u : ℝ => u/(1-u)) 4 (1/2:ℝ) := by convert h using 1 <;> norm_num
  exact h'.hasDerivWithinAt.congr_of_mem (fun u hu => ratio_left hu) (by simp)
theorem right_deriv : HasDerivWithinAt ratio (-4) (Ici (1/2:ℝ)) (1/2:ℝ) := by
  have h := ((hasDerivAt_const (1/2:ℝ) (1:ℝ)).sub (hasDerivAt_id (1/2:ℝ))).div
    (hasDerivAt_id (1/2:ℝ)) (by norm_num)
  have h' : HasDerivAt (fun u : ℝ => (1-u)/u) (-4) (1/2:ℝ) := by convert h using 1 <;> norm_num
  exact h'.hasDerivWithinAt.congr_of_mem (fun u hu => ratio_right hu) (by simp)
theorem ratio_not_differentiable_mid : ¬ DifferentiableAt ℝ ratio (1/2:ℝ) := by
  intro h
  have hl := left_deriv.derivWithin (uniqueDiffOn_Iic _ _ (by simp))
  have hr := right_deriv.derivWithin (uniqueDiffOn_Ici _ _ (by simp))
  rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic _ _ (by simp))] at hl
  rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ (by simp))] at hr
  linarith

def leftPrimitive (u : ℝ) : ℝ := -Real.log (1-u)-u
def rightPrimitive (u : ℝ) : ℝ := Real.log u-u

theorem left_primitive_deriv {u : ℝ} (hu : u < 1) :
    HasDerivAt leftPrimitive (u/(1-u)) u := by
  have hn : 1-id u ≠ 0 := by dsimp; linarith
  have h := (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).log hn).neg.sub (hasDerivAt_id u)
  convert h using 1
  simp only [id_eq,zero_sub,neg_div,neg_neg]
  field_simp [show 1-u ≠ 0 by linarith]
theorem right_primitive_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt rightPrimitive ((1-u)/u) u := by
  have h := (Real.hasDerivAt_log hu.ne').sub (hasDerivAt_id u)
  convert h using 1
  field_simp [hu.ne']
theorem left_integral : (∫ u in (0:ℝ)..(1/2),ratio u) = Real.log 2 - 1/2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1/2) (f:=leftPrimitive) (f':=ratio)
    (fun u hu => by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hu
      rw [ratio_left hu.2]
      exact left_primitive_deriv (by linarith [hu.2])) (ratio_continuous.intervalIntegrable _ _)
  rw [h]
  norm_num [leftPrimitive,Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
theorem right_integral : (∫ u in (1/2:ℝ)..1,ratio u) = Real.log 2 - 1/2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=1/2) (b:=1) (f:=rightPrimitive) (f':=ratio)
    (fun u hu => by
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hu
      rw [ratio_right hu.1]
      exact right_primitive_deriv (by linarith [hu.1])) (ratio_continuous.intervalIntegrable _ _)
  rw [h]
  norm_num [rightPrimitive,Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  <;> ring
theorem mean_ratio : (∫ u in (0:ℝ)..1,ratio u) = Real.log 4 - 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ratio_continuous.intervalIntegrable 0 (1/2)) (ratio_continuous.intervalIntegrable (1/2) 1),
    left_integral,right_integral,show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

def radialIntegrand (r : ℝ) : ℝ := 2*r*thickness r
def radialPrimitive (r : ℝ) : ℝ := 2*Real.log (1+r^2)-r^2
def lensVolume : ℝ := Real.pi * (∫ r in (0:ℝ)..1, radialIntegrand r)

theorem thickness_cont : Continuous thickness :=
  (continuous_const.sub (continuous_id.pow 2)).div (continuous_const.add (continuous_id.pow 2))
    (fun r => by positivity)
theorem radialIntegrand_cont : Continuous radialIntegrand :=
  (continuous_const.mul continuous_id).mul thickness_cont
theorem radial_primitive_deriv (r : ℝ) : HasDerivAt radialPrimitive (radialIntegrand r) r := by
  have h := (((hasDerivAt_const r (1:ℝ)).add ((hasDerivAt_id r).pow 2)).log
    (by positivity)).const_mul 2 |>.sub ((hasDerivAt_id r).pow 2)
  convert h using 1
  <;> simp [radialPrimitive,radialIntegrand,thickness]
  <;> field_simp
  <;> ring
theorem radial_integral : (∫ r in (0:ℝ)..1, radialIntegrand r) = 2*Real.log 2-1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => radial_primitive_deriv r) (radialIntegrand_cont.intervalIntegrable _ _)]
  norm_num [radialPrimitive]
theorem lens_volume : lensVolume = Real.pi*(2*Real.log 2-1) := by
  rw [lensVolume,radial_integral]
theorem mean_eq_volume : (∫ u in (0:ℝ)..1,ratio u) = lensVolume/Real.pi := by
  rw [mean_ratio,lens_volume,show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  field_simp [Real.pi_ne_zero]
  <;> ring

end M15.BrokenStick
