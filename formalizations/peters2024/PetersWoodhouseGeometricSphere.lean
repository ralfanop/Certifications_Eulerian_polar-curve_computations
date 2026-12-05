import PetersIncidenceGaugeTrajectory
import Mathlib

/-!
Peters et al. (2024), §§6.2–6.3. Woodhouse (1992), p.198.
Use the actual affine alpha-plane intersection with the initial plane
tau=0. The twistor label is (w,z), NOT w alone. Embed the spherical
parameter as the unit round slice t2=0 in the affine event space:
(x1,x2,t1,t2)=(x,y,z,0). The equatorial events have tau=0;
their incidence circles collapse in the initial plane, but their
twistor labels remain distinct because the orientation is retained.
This is a specified geometric realization, not an identification of
the entire real alpha-plane space with S², nor the uniquely intended
sphere (the article does not supply that embedding).
-/
namespace Peters2024
noncomputable section
open Metric Set Complex

abbrev WoodhouseOrientation := {z : ℂ // ‖z‖ = 1}
abbrev WoodhouseLabel := ℂ × WoodhouseOrientation

/-- The affine plane labelled by (w,z) is parametrized by its time
coordinate. In particular its unique initial-plane intersection
is (w,0). -/
def woodhousePlanePoint (w z t : ℂ) : Woodhouse.Event :=
  (w-star z*t,t)

theorem woodhousePlanePoint_incidence (w z t : ℂ) :
    Woodhouse.incidence z (woodhousePlanePoint w z t) = w := by
  unfold Woodhouse.incidence woodhousePlanePoint
  simp only
  ring

theorem woodhousePlanePoint_iff (w z : ℂ) (q : Woodhouse.Event) :
    Woodhouse.incidence z q = w ↔ q = woodhousePlanePoint w z q.2 := by
  constructor
  · intro h
    apply Prod.ext
    · change q.1 = w-star z*q.2
      unfold Woodhouse.incidence at h
      linear_combination h
    · rfl
  · intro h
    have he := congrArg (Woodhouse.incidence z) h
    exact he.trans (woodhousePlanePoint_incidence w z q.2)

theorem woodhousePlane_initial_intersection (w z : ℂ) :
    ∃! q : Woodhouse.Event, q.2 = 0 ∧ Woodhouse.incidence z q = w := by
  refine ⟨(w,0), ⟨rfl, by simp [Woodhouse.incidence]⟩, ?_⟩
  intro q h
  apply Prod.ext
  · simpa [Woodhouse.incidence, h.1] using h.2
  · exact h.1

/-- A point and an orientation determine the actual alpha-plane label,
including on the initial plane. -/
def woodhouseEventLabel (q : Woodhouse.Event) (z : WoodhouseOrientation) :
    WoodhouseLabel := (Woodhouse.incidence z.val q,z)

theorem continuous_woodhouseEventLabel :
    Continuous (fun p : Woodhouse.Event × WoodhouseOrientation =>
      woodhouseEventLabel p.1 p.2) := by
  have hx : Continuous (fun p : Woodhouse.Event × WoodhouseOrientation => p.1.1) :=
    continuous_fst.comp continuous_fst
  have ht : Continuous (fun p : Woodhouse.Event × WoodhouseOrientation => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hz : Continuous (fun p : Woodhouse.Event × WoodhouseOrientation => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (hx.add ((continuous_star.comp hz).mul ht)).prodMk continuous_snd

theorem woodhouseEventLabel_injective_orientation (q : Woodhouse.Event) :
    Function.Injective (woodhouseEventLabel q) := by
  intro z v h
  exact congrArg Prod.snd h

/-- Coordinates of the actual unshifted affine round slice. -/
def woodhouseRoundXi (p : Sphere 2) : ℂ :=
  (p.val 0 : ℂ) + (p.val 1 : ℂ)*Complex.I

def woodhouseRoundTau (p : Sphere 2) : ℂ := (p.val 2 : ℂ)

def woodhouseRoundEvent (p : Sphere 2) : Woodhouse.Event :=
  (woodhouseRoundXi p, woodhouseRoundTau p)

theorem continuous_woodhouseRoundEvent : Continuous woodhouseRoundEvent := by
  have hx : Continuous woodhouseRoundXi := continuous_petersWoodhouseXi
  have ht : Continuous woodhouseRoundTau :=
    Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) (2 : Fin 3)).comp
        continuous_subtype_val)
  exact hx.prodMk ht

/-- All three coordinates are recovered; the embedding is not a
projection collapsing the two hemispheres. -/
theorem woodhouseRoundEvent_injective : Function.Injective woodhouseRoundEvent := by
  intro p q h
  have hξ := congrArg Prod.fst h
  have hτ := congrArg Prod.snd h
  have h0 : p.val 0 = q.val 0 := by
    simpa [woodhouseRoundEvent, woodhouseRoundXi, Complex.mul_re] using
      congrArg Complex.re hξ
  have h1 : p.val 1 = q.val 1 := by
    simpa [woodhouseRoundEvent, woodhouseRoundXi, Complex.mul_im] using
      congrArg Complex.im hξ
  have h2 : p.val 2 = q.val 2 := by
    simpa [woodhouseRoundEvent, woodhouseRoundTau] using congrArg Complex.re hτ
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem continuous_woodhouseRoundLabels :
    Continuous (fun p : Sphere 2 × WoodhouseOrientation =>
      woodhouseEventLabel (woodhouseRoundEvent p.1) p.2) :=
  continuous_woodhouseEventLabel.comp
    ((continuous_woodhouseRoundEvent.comp continuous_fst).prodMk continuous_snd)

theorem woodhouseRoundLabel_actual_intersection (p : Sphere 2)
    (z : WoodhouseOrientation) :
    ∃! q : Woodhouse.Event, q.2 = 0 ∧
      Woodhouse.incidence z.val q =
        (woodhouseEventLabel (woodhouseRoundEvent p) z).1 :=
  woodhousePlane_initial_intersection _ _

/-- The two actual intersections at orientations +1 and -1 are
continuous, derived from the full incidence geometry. -/
theorem continuous_woodhouseRound_two_intersections :
    Continuous (fun p : Sphere 2 =>
      Woodhouse.incidence 1 (woodhouseRoundEvent p)) ∧
    Continuous (fun p : Sphere 2 =>
      Woodhouse.incidence (-1) (woodhouseRoundEvent p)) := by
  exact (woodhouse_continuous_iff_two_incidence woodhouseRoundXi woodhouseRoundTau).mp
    ⟨continuous_fst.comp continuous_woodhouseRoundEvent,
      continuous_snd.comp continuous_woodhouseRoundEvent⟩

theorem thm_6_2_woodhouse_round_slice
    (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f) :
    ∃ p : Sphere 2,
      woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f p =
        woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f (-p) :=
  thm_6_2_woodhouse_two_incidence _ _ f
    continuous_woodhouseRound_two_intersections.1
    continuous_woodhouseRound_two_intersections.2 hf

theorem cor_6_3_woodhouse_round_slice
    (f : ℂ × ℂ × ℂ → ℂ) (hf : Continuous f) :
    ∃ p : Sphere 2,
      woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f p =
        woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f (-p) ∧
      ∃ d : DiscreteArc p (-p),
      ∃ k : DiscreteArc
        (complexCoordinates (woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f p))
        (complexCoordinates (woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f p)),
      (∀ t : unitInterval, k.path t =
        complexCoordinates (woodhouseIntegral woodhouseRoundXi woodhouseRoundTau f (d.path t))) ∧
      k.path.Homotopic (Path.refl _) :=
  cor_6_3_woodhouse_two_incidence _ _ f
    continuous_woodhouseRound_two_intersections.1
    continuous_woodhouseRound_two_intersections.2 hf

end
end Peters2024

#print axioms Peters2024.woodhousePlanePoint_incidence
#print axioms Peters2024.woodhousePlanePoint_iff
#print axioms Peters2024.woodhousePlane_initial_intersection
#print axioms Peters2024.continuous_woodhouseEventLabel
#print axioms Peters2024.woodhouseEventLabel_injective_orientation
#print axioms Peters2024.continuous_woodhouseRoundEvent
#print axioms Peters2024.woodhouseRoundEvent_injective
#print axioms Peters2024.continuous_woodhouseRoundLabels
#print axioms Peters2024.woodhouseRoundLabel_actual_intersection
#print axioms Peters2024.continuous_woodhouseRound_two_intersections
#print axioms Peters2024.thm_6_2_woodhouse_round_slice
#print axioms Peters2024.cor_6_3_woodhouse_round_slice
