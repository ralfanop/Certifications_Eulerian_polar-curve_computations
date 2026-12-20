import Mathlib
import Manuscript17.Dec17AngularEndpoints
noncomputable section
namespace Manuscript17.Thm85EndpointGrowth
open Set Real MeasureTheory intervalIntegral
open Manuscript17.Dec17AngularEndpoints
/-! The unbounded-conditioning argument of Thm. 8.5 needs actual
growth of P at the singular angular endpoint. This module transfers
a local inverse-profile pole lower bound to a quantitative
P(a) >= c/(2 sqrt(1/2-a)). The inverse-profile pole itself remains
an explicit hypothesis; no classical trigonometric bound is reproved. -/
def gap (a : ℝ) : ℝ := 1/2-a
def leftEdge (a : ℝ) : ℝ := Real.pi/2-Real.sqrt (gap a)

theorem angular_gap_positive (a u : ℝ) (ha : 0 ≤ a) (ha' : a < 1/2) :
    0 < 1/2-a*Real.sin u := by
  have h := mul_le_mul_of_nonneg_left (Real.sin_le_one u) ha
  linarith

theorem angular_tail_square (a u : ℝ) (ha : a < 1/2)
    (hu : u ∈ Icc (leftEdge a) (Real.pi/2)) :
    (Real.pi/2-u)^2 ≤ gap a := by
  have hg : 0 ≤ gap a := by unfold gap; linarith
  have hu0 : 0 ≤ Real.pi/2-u := sub_nonneg.mpr hu.2
  have hu1 : Real.pi/2-u ≤ Real.sqrt (gap a) := by
    have h := hu.1
    unfold leftEdge at h
    linarith
  have h := pow_le_pow_left₀ hu0 hu1 2
  rwa [Real.sq_sqrt hg] at h

theorem angular_tail_gap_le (a u : ℝ) (ha : 0 ≤ a) (ha' : a < 1/2)
    (hu : u ∈ Icc (leftEdge a) (Real.pi/2)) :
    1/2-a*Real.sin u ≤ 2*gap a := by
  have h := angular_tail_square a u ha' hu
  have hc : 1-(Real.pi/2-u)^2/2 ≤ Real.sin u := by
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi/2-u)
    rwa [← Real.sin_pi_div_two_sub, show Real.pi/2-(Real.pi/2-u)=u by ring] at hcos
  have h1 := mul_le_mul_of_nonneg_left hc ha
  have h2 := mul_le_mul_of_nonneg_left h ha
  have h3 : a*gap a ≤ gap a := by
    apply mul_le_of_le_one_left
    · unfold gap; linarith
    · linarith
  unfold gap at *
  nlinarith

theorem angular_tail_density_lower (h : ℝ→ℝ) (a c u : ℝ) (ha : 0 ≤ a)
    (ha' : a < 1/2) (hc : 0 ≤ c)
    (hu : u ∈ Icc (leftEdge a) (Real.pi/2))
    (hpole : c/(1/2-a*Real.sin u) ≤ h (a*Real.sin u)) :
    c/(2*gap a) ≤ h (a*Real.sin u) := by
  have hh := div_le_div_of_nonneg_left hc (angular_gap_positive a u ha ha')
    (angular_tail_gap_le a u ha ha' hu)
  exact hh.trans hpole

theorem angular_P_growth (h : ℝ→ℝ) (a c : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c)
    (hcont : ContinuousOn (fun u => h (a*Real.sin u)) (Icc 0 (Real.pi/2)))
    (hleft : 0 ≤ leftEdge a)
    (hnon : ∀ u ∈ Icc (0:ℝ) (Real.pi/2), 0 ≤ h (a*Real.sin u))
    (hpole : ∀ u ∈ Icc (leftEdge a) (Real.pi/2),
      c/(1/2-a*Real.sin u) ≤ h (a*Real.sin u)) :
    c/(2*Real.sqrt (gap a)) ≤ P h a := by
  let b := leftEdge a
  have hg : 0 < gap a := by unfold gap; linarith
  have hb : b ≤ Real.pi/2 := by dsimp [b,leftEdge]; linarith [Real.sqrt_nonneg (gap a)]
  have hb0 : 0 ≤ b := hleft
  have hf : IntervalIntegrable (fun u => h (a*Real.sin u)) volume 0 b :=
    (hcont.mono (fun u hu => ⟨hu.1,hu.2.trans hb⟩)).intervalIntegrable_of_Icc hb0
  have hs' : IntervalIntegrable (fun u => h (a*Real.sin u)) volume b (Real.pi/2) :=
    (hcont.mono (fun u hu => ⟨hb0.trans hu.1,hu.2⟩)).intervalIntegrable_of_Icc hb
  have hfirst : 0 ≤ ∫ u in (0:ℝ)..b, h (a*Real.sin u) := by
    apply intervalIntegral.integral_nonneg hleft
    intro u hu
    exact hnon u ⟨hu.1,hu.2.trans hb⟩
  have hsecond : (∫ _ in b..(Real.pi/2), c/(2*gap a)) ≤
      ∫ u in b..(Real.pi/2), h (a*Real.sin u) := by
    apply intervalIntegral.integral_mono_on hb (continuous_const.intervalIntegrable _ _) hs'
    intro u hu
    exact angular_tail_density_lower h a c u ha ha' hc hu (hpole u hu)
  have he : (∫ _ in b..(Real.pi/2), c/(2*gap a)) = c/(2*Real.sqrt (gap a)) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hwidth : Real.pi/2-b = Real.sqrt (gap a) := by dsimp [b,leftEdge]; ring
    rw [hwidth]
    have hs := Real.sq_sqrt hg.le
    field_simp [hg.ne',(Real.sqrt_pos.2 hg).ne'] <;> nlinarith
  rw [he] at hsecond
  unfold P
  rw [← intervalIntegral.integral_add_adjacent_intervals hf hs']
  linarith

#print axioms angular_gap_positive
#print axioms angular_tail_square
#print axioms angular_tail_gap_le
#print axioms angular_tail_density_lower
#print axioms angular_P_growth
end Manuscript17.Thm85EndpointGrowth
