import Mathlib
import Manuscript17.CassiniIntrinsicPath20261129

noncomputable section
namespace Manuscript17.CassiniIntrinsicMetric
open Set Real intervalIntegral MeasureTheory
open Manuscript17.CassiniIntrinsicPath Manuscript17.CassiniMeridian

theorem arc_reverse {x y : Point} {a : ℝ} (h : ArcCost x y a) :
    ArcCost y x a := by
  cases h with
  | curve γ v l r hreg hder hint =>
    have hr : ArcCost (γ r) (γ l)
        |∫ u in r..l, speed (γ u) (v u)| :=
      ArcCost.curve γ v r l
        (by simpa only [uIcc_comm] using hreg)
        (by simpa only [uIcc_comm] using hder) hint.symm
    rwa [intervalIntegral.integral_symm, abs_neg] at hr

theorem path_append {x y z : Point} {a b : ℝ}
    (ha : PathCost x y a) (hb : PathCost y z b) :
    PathCost x z (a+b) := by
  induction ha with
  | nil => simpa only [zero_add] using hb
  | cons h₁ h₂ ih =>
    simpa only [add_assoc] using PathCost.cons h₁ (ih hb)

theorem path_reverse {x y : Point} {a : ℝ} (h : PathCost x y a) :
    PathCost y x a := by
  induction h with
  | nil => exact PathCost.nil _
  | cons ha hb ih =>
    have hr := PathCost.cons (arc_reverse ha) (PathCost.nil _)
    have he := path_append ih hr
    simpa only [add_zero, add_comm] using he

theorem cost_set_symm (x y : Point) :
    {l | PathCost x y l} = {l | PathCost y x l} := by
  ext l
  exact ⟨path_reverse, path_reverse⟩

theorem distance_symm (x y : Point) :
    intrinsicDistance x y = intrinsicDistance y x := by
  unfold intrinsicDistance
  rw [cost_set_symm]

theorem distance_nonneg {x y : Point} (h : ∃ a, PathCost x y a) :
    0 ≤ intrinsicDistance x y := by
  unfold intrinsicDistance
  apply le_csInf
  · exact h
  · intro a ha
    exact path_nonneg ha

theorem distance_self (x : Point) : intrinsicDistance x x = 0 := by
  exact le_antisymm (distance_le_path (PathCost.nil x))
    (distance_nonneg ⟨0,PathCost.nil x⟩)

/-- Approximation from above of the infimum by actual admissible paths. -/
theorem path_approx {x y : Point} (h : ∃ a, PathCost x y a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a, PathCost x y a ∧ a < intrinsicDistance x y + ε := by
  by_contra! hn
  have hl : intrinsicDistance x y + ε ≤ intrinsicDistance x y := by
    unfold intrinsicDistance
    apply le_csInf h
    intro a ha
    exact hn a ha
  linarith

theorem distance_triangle {x y z : Point}
    (hxy : ∃ a, PathCost x y a) (hyz : ∃ b, PathCost y z b) :
    intrinsicDistance x z ≤ intrinsicDistance x y + intrinsicDistance y z := by
  by_contra! h
  let ε := (intrinsicDistance x z -
    (intrinsicDistance x y + intrinsicDistance y z))/3
  have hp : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨a,ha,ha'⟩ := path_approx hxy ε hp
  obtain ⟨b,hb,hb'⟩ := path_approx hyz ε hp
  have hc := distance_le_path (path_append ha hb)
  dsimp [ε] at ha' hb'
  linarith

/-- All regular latitude-coordinate points are joined by genuine paths. -/
theorem latitude_path_exists (s q p r : ℝ)
    (hs : 0 < s) (hq : 0 < q) (hs' : s ≤ π/2) (hq' : q ≤ π/2) :
    ∃ a, PathCost (latitude s p) (latitude q r) a :=
  ⟨_, PathCost.cons (meridian_arc s q p hs hq hs' hq')
    (PathCost.cons (parallel_arc q p r hq hq') (PathCost.nil _))⟩

/-- The triangle inequality on latitude coordinates follows without an
additional path-existence assumption. Separation remains a separate task. -/
theorem latitude_triangle (s q t p r u : ℝ)
    (hs : 0 < s) (hq : 0 < q) (ht : 0 < t)
    (hs' : s ≤ π/2) (hq' : q ≤ π/2) (ht' : t ≤ π/2) :
    intrinsicDistance (latitude s p) (latitude t u) ≤
      intrinsicDistance (latitude s p) (latitude q r) +
      intrinsicDistance (latitude q r) (latitude t u) :=
  distance_triangle (latitude_path_exists s q p r hs hq hs' hq')
    (latitude_path_exists q t r u hq ht hq' ht')

#print axioms arc_reverse
#print axioms path_append
#print axioms path_reverse
#print axioms cost_set_symm
#print axioms distance_symm
#print axioms distance_nonneg
#print axioms distance_self
#print axioms path_approx
#print axioms distance_triangle
#print axioms latitude_path_exists
#print axioms latitude_triangle
end Manuscript17.CassiniIntrinsicMetric
