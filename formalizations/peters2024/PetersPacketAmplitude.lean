import Mathlib
import BorsukUlamTwo
import WoodhouseContinuity

/-!
Peters et al. (2024), §5.6: a real-time observable on the actual L² space
of the sphere. A continuous family of wave packets replaces point evaluation
of a distributional propagator. This is a precise corrected version, not an
identification of the original pointwise path integral. Classical existence
of the unitary evolution and strong Abel convergence, when used, are inputs.
-/
namespace Peters2024
noncomputable section
open MeasureTheory Filter Topology

abbrev SphereL2 (μ : Measure (Sphere 2)) := Lp ℂ 2 μ

/-- A fixed-duration transition amplitude between prescribed L² packets. -/
def spherePacketAmplitude {μ : Measure (Sphere 2)}
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (W : Sphere 2 → SphereL2 μ) (b a : Sphere 2) : ℂ :=
  inner ℂ (W b) (U (W a))

/-- Unlike a pointwise real-time kernel, the packet amplitude is a genuine
continuous complex observable whenever the packet family is norm-continuous. -/
theorem continuous_spherePacketAmplitude {μ : Measure (Sphere 2)}
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (W : Sphere 2 → SphereL2 μ) (hW : Continuous W) (b : Sphere 2) :
    Continuous (spherePacketAmplitude U W b) := by
  exact (continuous_const : Continuous (fun _ : Sphere 2 => W b)).inner
    (U.continuous.comp hW)

/-- The corrected real-time version of §5.6 on S², with actual L²
transition amplitudes, and with the required intermediate-point paths.
Use the already certified article theorem and Borsuk–Ulam bridge. -/
theorem thm_5_6_spherePacketAmplitude {μ : Measure (Sphere 2)}
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (W : Sphere 2 → SphereL2 μ) (hW : Continuous W) (b : Sphere 2) :
    ∃ a : Sphere 2,
      spherePacketAmplitude U W b a = spherePacketAmplitude U W b (-a) ∧
      Nonempty (Path a b) ∧ Nonempty (Path b (-a)) := by
  let K : Sphere 2 → Sphere 2 → Coordinates 2 :=
    fun x y => complexCoordinates (spherePacketAmplitude U W x y)
  have hK : Continuous (K b) :=
    continuous_complexCoordinates.comp (continuous_spherePacketAmplitude U W hW b)
  obtain ⟨a, ha, hpath1, hpath2⟩ :=
    thm_5_6_continuous_kernel_dim2 K b hK
  exact ⟨a, injective_complexCoordinates ha, hpath1, hpath2⟩

/-- Rotation of both endpoint packets preserves the amplitude if the
geometric symmetry is implemented unitarily and commutes with evolution.
For the round sphere quarter-turn, this gives the non-antipodal endpoint
equality without invoking a pointwise propagator. -/
theorem spherePacketAmplitude_covariant {μ : Measure (Sphere 2)}
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (W : Sphere 2 → SphereL2 μ) (R : Sphere 2 → Sphere 2)
    (V : SphereL2 μ ≃ₗᵢ[ℂ] SphereL2 μ)
    (hW : ∀ p, W (R p) = V (W p))
    (hU : ∀ u, U (V u) = V (U u))
    (b a : Sphere 2) :
    spherePacketAmplitude U W (R b) (R a) = spherePacketAmplitude U W b a := by
  unfold spherePacketAmplitude
  rw [hW, hW, hU]
  exact V.inner_map_map _ _

/-- Strong operator convergence is sufficient for convergence of the
specified packet amplitude. No inference to pointwise kernels is made. -/
theorem spherePacketAmplitude_strong_limit {μ : Measure (Sphere 2)}
    {D : Type*} (l : Filter D)
    (Uε : D → SphereL2 μ →L[ℂ] SphereL2 μ)
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (W : Sphere 2 → SphereL2 μ)
    (hstrong : ∀ u, Tendsto (fun d => Uε d u) l (𝓝 (U u)))
    (b a : Sphere 2) :
    Tendsto (fun d => spherePacketAmplitude (Uε d) W b a) l
      (𝓝 (spherePacketAmplitude U W b a)) := by
  exact (tendsto_const_nhds (x := W b)).inner (hstrong (W a))

end
end Peters2024

#print axioms Peters2024.continuous_spherePacketAmplitude
#print axioms Peters2024.thm_5_6_spherePacketAmplitude
#print axioms Peters2024.spherePacketAmplitude_covariant
#print axioms Peters2024.spherePacketAmplitude_strong_limit
