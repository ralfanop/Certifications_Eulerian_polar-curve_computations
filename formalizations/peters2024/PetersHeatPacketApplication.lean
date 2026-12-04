import PetersPacketAmplitude
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
Article-specific §5.6 application: use the classical scalar heat kernel of
the round sphere as the initial/final packet profile. The classical input
is the kernel itself and its properties, NOT a new construction of the
Laplace–Beltrami operator or a second heat-kernel theorem.

N. Berline, E. Getzler, M. Vergne, Heat Kernels and Dirac Operators,
Springer, 1992, Proposition 2.17, Theorem 2.23 and p. 86
(smooth heat kernel and uniqueness); Proposition 2.33, p. 89
(self-adjoint realization). Specialize to the scalar Laplacian and
Riemannian area on the round sphere. The diagonal nonvanishing and
covariance of its slices, and commutation of the evolution, are explicit
classical premises. No assertion of a continuous unsmeared real-time kernel.
-/
namespace Peters2024
noncomputable section
open MeasureTheory Metric ContinuousMap

variable {μ : Measure (Sphere 2)} [IsFiniteMeasure μ]

/-- At a fixed positive heat time, turn the classical smooth kernel
into its continuous column on the sphere. -/
def heatPacketSection (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (a : Sphere 2) : C(Sphere 2, ℂ) :=
  ⟨fun x => p (x, a), hp.comp (continuous_id.prodMk continuous_const)⟩

/-- Use the actual Mathlib continuous-function embedding into L². -/
def heatPacketColumn (μ : Measure (Sphere 2)) [IsFiniteMeasure μ]
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p) (a : Sphere 2) :
    SphereL2 μ :=
  ContinuousMap.toLp 2 μ ℂ (heatPacketSection p hp a)

/-- The prescribed normalized heat packet, not an arbitrary packet family. -/
def sphereHeatPacket (μ : Measure (Sphere 2)) [IsFiniteMeasure μ]
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p) (a : Sphere 2) :
    SphereL2 μ :=
  ((‖heatPacketColumn μ p hp a‖⁻¹ : ℝ) : ℂ) • heatPacketColumn μ p hp a

/-- Nonvanishing of the classical diagonal suffices for the specific
normalization on the sphere with its full-support area measure. -/
theorem heatPacketColumn_ne_zero [μ.IsOpenPosMeasure]
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (hd : ∀ a, p (a, a) ≠ 0) (a : Sphere 2) :
    heatPacketColumn μ p hp a ≠ 0 := by
  intro hz
  have h : heatPacketSection p hp a = 0 :=
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ)
      (by simpa [heatPacketColumn] using hz)
  have he := congrArg (fun f : C(Sphere 2, ℂ) => f a) h
  exact hd a (by simpa [heatPacketSection] using he)

/-- The normalized column has unit L² norm. -/
theorem sphereHeatPacket_norm [μ.IsOpenPosMeasure]
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (hd : ∀ a, p (a, a) ≠ 0) (a : Sphere 2) :
    ‖sphereHeatPacket μ p hp a‖ = 1 := by
  have hn : ‖heatPacketColumn μ p hp a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (heatPacketColumn_ne_zero (μ := μ) p hp hd a)
  rw [sphereHeatPacket, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]

/-- Joint continuity of the classical kernel on the compact sphere
supplies the continuity hypothesis of the certified article application. -/
theorem continuous_sphereHeatPacket [μ.IsOpenPosMeasure]
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (hd : ∀ a, p (a, a) ≠ 0) :
    Continuous (sphereHeatPacket μ p hp) := by
  have hs : Continuous (heatPacketSection p hp) := by
    apply continuous_of_continuous_uncurry
    change Continuous (fun q : Sphere 2 × Sphere 2 => p (q.2, q.1))
    exact hp.comp (continuous_snd.prodMk continuous_fst)
  have hc : Continuous (heatPacketColumn μ p hp) :=
    (ContinuousMap.toLp 2 μ ℂ).continuous.comp hs
  have hn : ∀ a, ‖heatPacketColumn μ p hp a‖ ≠ 0 :=
    fun a => norm_ne_zero_iff.mpr (heatPacketColumn_ne_zero (μ := μ) p hp hd a)
  have hi := Complex.continuous_ofReal.comp (hc.norm.inv₀ hn)
  exact hi.smul hc

/-- Classical rotational covariance of the columns descends to the
specific normalized packets; no new proof of heat-kernel covariance. -/
theorem sphereHeatPacket_covariant
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (R : Sphere 2 → Sphere 2) (V : SphereL2 μ ≃ₗᵢ[ℂ] SphereL2 μ)
    (hcov : ∀ a, heatPacketColumn μ p hp (R a) = V (heatPacketColumn μ p hp a))
    (a : Sphere 2) :
    sphereHeatPacket μ p hp (R a) = V (sphereHeatPacket μ p hp a) := by
  simp only [sphereHeatPacket, hcov, V.norm_map, map_smul]

/-- Instantiate the already certified §5.6 packet-amplitude result
on these explicit normalized heat columns. -/
theorem thm_5_6_heatPacketAmplitude [μ.IsOpenPosMeasure]
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (hd : ∀ a, p (a, a) ≠ 0) (b : Sphere 2) :
    ∃ a : Sphere 2,
      spherePacketAmplitude U (sphereHeatPacket μ p hp) b a =
        spherePacketAmplitude U (sphereHeatPacket μ p hp) b (-a) ∧
      Nonempty (Path a b) ∧ Nonempty (Path b (-a)) :=
  thm_5_6_spherePacketAmplitude U (sphereHeatPacket μ p hp)
    (continuous_sphereHeatPacket (μ := μ) p hp hd) b

/-- The specified rotation fixes the intermediate point and sends one
initial point to the other. Apply the certified covariance theorem,
without requiring a continuous pointwise real-time propagator. -/
theorem thm_5_6_heatPacket_rotatedEndpoints
    (U : SphereL2 μ →L[ℂ] SphereL2 μ)
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (R : Sphere 2 → Sphere 2) (V : SphereL2 μ ≃ₗᵢ[ℂ] SphereL2 μ)
    (hcov : ∀ a, heatPacketColumn μ p hp (R a) = V (heatPacketColumn μ p hp a))
    (hU : ∀ u, U (V u) = V (U u))
    (b a a' : Sphere 2) (hb : R b = b) (ha : R a = a') :
    spherePacketAmplitude U (sphereHeatPacket μ p hp) b a =
      spherePacketAmplitude U (sphereHeatPacket μ p hp) b a' := by
  have h := spherePacketAmplitude_covariant U (sphereHeatPacket μ p hp) R V
    (sphereHeatPacket_covariant p hp R V hcov) hU b a
  rw [hb, ha] at h
  exact h.symm

end
end Peters2024

#print axioms Peters2024.heatPacketColumn_ne_zero
#print axioms Peters2024.sphereHeatPacket_norm
#print axioms Peters2024.continuous_sphereHeatPacket
#print axioms Peters2024.sphereHeatPacket_covariant
#print axioms Peters2024.thm_5_6_heatPacketAmplitude
#print axioms Peters2024.thm_5_6_heatPacket_rotatedEndpoints
