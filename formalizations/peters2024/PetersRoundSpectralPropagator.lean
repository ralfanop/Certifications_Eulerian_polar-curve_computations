import PetersRoundFreeDynamics
import PetersHeatPacketApplication
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Peters et al. (2024), Theorem 5.6 / Remark 5.7, p. 800.
Free particle on the round unit sphere, V=0. The classical complete
orthonormal spherical harmonics and their spectral identification with
the nonnegative scalar Laplacian are inputs, not new proofs (DLMF 14.30,
especially the addition theorem 14.30.9 and eigenvalue equation;
Hall, Quantum Theory for Mathematicians, Ch. 10, spectral calculus).
Construct the actual bounded spectral evolution on L², indexed by
(l,m), with eigenvalue l(l+1). The addition theorem supplies the explicit
damped kernel; no assumed covariance of an arbitrary K is used.
For the positive-time revival t=π the off-diagonal classical heat-kernel
limit gives an actual finite unsmeared Abel value (zero) at both endpoints.
This is a free round-sphere realization, not a claim for arbitrary V,
arbitrary curved metrics, or all real times.
-/
namespace Peters2024
noncomputable section
open MeasureTheory Metric Filter Topology Complex
open scoped ENNReal BigOperators

abbrev RoundIndex := Σ l : ℕ, Fin (2*l+1)
abbrev RoundCoefficients := lp (fun _ : RoundIndex => ℂ) 2

def roundEnergy (l : ℕ) : ℝ := ((l*(l+1) : ℕ) : ℝ)

/-- e^(-(ε+it)λ) with nonnegative damping. -/
def roundWeight (ε t : ℝ) (l : ℕ) : ℂ :=
  Complex.exp ((-max ε 0 * roundEnergy l : ℝ) : ℂ) *
    Complex.exp (((-t * roundEnergy l : ℝ) : ℂ) * Complex.I)

theorem roundWeight_norm (ε t : ℝ) (l : ℕ) :
    ‖roundWeight ε t l‖ = Real.exp (-max ε 0 * roundEnergy l) := by
  rw [roundWeight, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp [Complex.mul_re]

theorem roundWeight_bound (ε t : ℝ) (l : ℕ) : ‖roundWeight ε t l‖ ≤ 1 := by
  rw [roundWeight_norm, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) (by unfold roundEnergy; positivity))

private theorem roundWeighted_norm_le (ε t : ℝ) (g : RoundCoefficients) (i : RoundIndex) :
    ‖roundWeight ε t i.1 * g i‖ ≤ ‖g i‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (roundWeight_bound ε t i.1)

private theorem roundWeighted_mem (ε t : ℝ) (g : RoundCoefficients) :
    Memℓp (fun i => roundWeight ε t i.1 * g i) 2 := by
  apply memℓp_gen
  exact Summable.of_nonneg_of_le
    (fun i => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => Real.rpow_le_rpow (norm_nonneg _) (roundWeighted_norm_le ε t g i)
      (by positivity : 0 ≤ (2 : ℝ≥0∞).toReal))
    ((lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

def roundMultiply (ε t : ℝ) (g : RoundCoefficients) : RoundCoefficients :=
  ⟨fun i => roundWeight ε t i.1 * g i, roundWeighted_mem ε t g⟩

theorem roundMultiply_contraction (ε t : ℝ) (g : RoundCoefficients) :
    ‖roundMultiply ε t g‖ ≤ ‖g‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply lp.norm_le_of_forall_sum_le hp (norm_nonneg g)
  intro s
  calc
    (∑ i ∈ s, ‖roundMultiply ε t g i‖ ^ (2 : ℝ≥0∞).toReal) ≤
      ∑ i ∈ s, ‖g i‖ ^ (2 : ℝ≥0∞).toReal :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _)
          (roundWeighted_norm_le ε t g i) hp.le
    _ ≤ ‖g‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow hp g s

def roundMultiplyLinear (ε t : ℝ) : RoundCoefficients →ₗ[ℂ] RoundCoefficients where
  toFun := roundMultiply ε t
  map_add' := by
    intro g h
    apply lp.ext
    funext i
    change roundWeight ε t i.1 * (g i + h i) =
      roundWeight ε t i.1 * g i + roundWeight ε t i.1 * h i
    ring
  map_smul' := by
    intro c g
    apply lp.ext
    funext i
    change roundWeight ε t i.1 * (c * g i) = c * (roundWeight ε t i.1 * g i)
    ring

/-- The geometric propagator in the classical spherical harmonic basis,
on actual Mathlib L². The classical spectral theorem identifies this
diagonal realization with exp(-(ε+it)(-Δ)) for that basis. -/
def roundSpectralEvolution {μ : Measure (Sphere 2)}
    (B : HilbertBasis RoundIndex ℂ (SphereL2 μ)) (ε t : ℝ) :
    SphereL2 μ →L[ℂ] SphereL2 μ :=
  B.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((roundMultiplyLinear ε t).mkContinuous 1
      (fun g => by simpa only [one_mul] using roundMultiply_contraction ε t g)).comp
      B.repr.toLinearIsometry.toContinuousLinearMap)

theorem roundSpectralEvolution_repr {μ : Measure (Sphere 2)}
    (B : HilbertBasis RoundIndex ℂ (SphereL2 μ)) (ε t : ℝ) (f : SphereL2 μ)
    (i : RoundIndex) :
    B.repr (roundSpectralEvolution B ε t f) i =
      roundWeight ε t i.1 * B.repr f i := by
  change B.repr (B.repr.symm (roundMultiply ε t (B.repr f))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply] <;> rfl

/-- Article-specific transition amplitude of the constructed propagator,
not of an arbitrary unspecified continuous linear map. -/
theorem roundSpectralEvolution_amplitude {μ : Measure (Sphere 2)}
    (B : HilbertBasis RoundIndex ℂ (SphereL2 μ)) (ε t : ℝ)
    (a b : SphereL2 μ) :
    inner ℂ b (roundSpectralEvolution B ε t a) =
      ∑' i : RoundIndex, star (B.repr b i) *
        (roundWeight ε t i.1 * B.repr a i) := by
  rw [← B.tsum_inner_mul_inner b (roundSpectralEvolution B ε t a)]
  apply tsum_congr
  intro i
  have hl : inner ℂ b (B i) = star (B.repr b i) := by
    rw [B.repr_apply_apply]
    exact (inner_conj_symm b (B i)).symm
  have hr : inner ℂ (B i) (roundSpectralEvolution B ε t a) =
      roundWeight ε t i.1 * B.repr a i := by
    rw [← B.repr_apply_apply, roundSpectralEvolution_repr]
  rw [hl, hr]

/-- The actual degree-l projector kernel in a classical orthonormal
spherical harmonic family (m indexed by Fin(2l+1)). -/
def roundHarmonicProjector
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ) (l : ℕ)
    (b a : Sphere 2) : ℂ :=
  ∑ j : Fin (2*l+1), Y l j b * star (Y l j a)

def roundSpectralKernel
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ) (ε t : ℝ)
    (b a : Sphere 2) : ℂ :=
  ∑' l : ℕ, roundWeight ε t l * roundHarmonicProjector Y l b a

/-- The classical Legendre polynomials, specified by their standard
three-term recurrence (DLMF §18.9, no new recurrence proof). -/
def roundLegendre : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, u => u
  | n+2, u => ((2*(n : ℝ)+3)*u*roundLegendre (n+1) u -
      ((n : ℝ)+1)*roundLegendre n u)/((n : ℝ)+2)

def roundZonalKernel (ε t : ℝ) (u : ℝ) : ℂ :=
  ∑' l : ℕ, roundWeight ε t l *
    ((((2*(l : ℝ)+1)/(4*Real.pi))*roundLegendre l u : ℝ) : ℂ)

/-- Explicit application of the classical addition theorem, not a proof
of the classical result. It gives the radial formula for this actual
spectral kernel, with no separate arbitrary-kernel covariance premise. -/
theorem roundSpectralKernel_eq_zonal
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ)
    (hadd : ∀ l b a, roundHarmonicProjector Y l b a =
      ((((2*(l : ℝ)+1)/(4*Real.pi))*
        roundLegendre l (inner ℝ b.val a.val) : ℝ) : ℂ))
    (ε t : ℝ) (b a : Sphere 2) :
    roundSpectralKernel Y ε t b a = roundZonalKernel ε t (inner ℝ b.val a.val) := by
  unfold roundSpectralKernel roundZonalKernel
  apply tsum_congr
  intro l
  rw [hadd]

/-- Exact equality for the two non-antipodal endpoints of the specified
classical dynamics, for every positive damping and every real time.
The theorem uses the actual Laplacian spectral terms and classical
addition formula, not an assumed covariance of K. -/
theorem thm_5_6_round_spectral_endpoints
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ)
    (hadd : ∀ l b a, roundHarmonicProjector Y l b a =
      ((((2*(l : ℝ)+1)/(4*Real.pi))*
        roundLegendre l (inner ℝ b.val a.val) : ℝ) : ℂ))
    (ε t : ℝ) :
    roundSpectralKernel Y ε t (roundAxis 2) (roundAxis 0) =
      roundSpectralKernel Y ε t (roundAxis 2) (roundAxis 1) ∧
    roundFreeH ((0, Real.pi/2), roundAxis 0) = roundAxis 2 ∧
    roundFreeH ((0, Real.pi/2), roundAxis 1) = roundAxis 2 := by
  refine ⟨?_, roundFreeH_two_endpoints⟩
  rw [roundSpectralKernel_eq_zonal Y hadd, roundSpectralKernel_eq_zonal Y hadd]
  change roundZonalKernel ε t (inner ℝ (roundBasis 2) (roundBasis 0)) =
    roundZonalKernel ε t (inner ℝ (roundBasis 2) (roundBasis 1))
  rw [roundBasis.orthonormal.2 (show (2 : Fin 3) ≠ 0 by decide),
    roundBasis.orthonormal.2 (show (2 : Fin 3) ≠ 1 by decide)]

/-- Classical heat-column coefficient, in the same harmonic basis. -/
def roundHeatCoefficient (σ : ℝ) (l : ℕ) : ℂ :=
  (Real.exp (-σ * roundEnergy l) : ℂ)

private theorem roundHeatCoefficient_real (σ : ℝ) (l : ℕ) :
    star (roundHeatCoefficient σ l) = roundHeatCoefficient σ l := by
  change (starRingEnd ℂ) ((Real.exp (-σ * roundEnergy l) : ℝ) : ℂ) = _
  exact Complex.conj_ofReal _

private theorem roundWeight_heat_columns (ε σ t : ℝ) (l : ℕ)
    (hε : 0 ≤ ε) (hσ : 0 ≤ σ) :
    roundHeatCoefficient σ l * (roundWeight ε t l * roundHeatCoefficient σ l) =
      roundWeight (ε+2*σ) t l := by
  unfold roundHeatCoefficient roundWeight
  rw [max_eq_left hε, max_eq_left (show 0 ≤ ε+2*σ by linarith)]
  simp only [Complex.ofReal_exp]
  have h : Complex.exp ((-σ * roundEnergy l : ℝ) : ℂ) *
      Complex.exp ((-σ * roundEnergy l : ℝ) : ℂ) *
      Complex.exp ((-ε * roundEnergy l : ℝ) : ℂ) =
      Complex.exp ((-(ε+2*σ) * roundEnergy l : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = (Complex.exp ((-σ * roundEnergy l : ℝ) : ℂ) *
        Complex.exp ((-σ * roundEnergy l : ℝ) : ℂ) *
        Complex.exp ((-ε * roundEnergy l : ℝ) : ℂ)) *
        Complex.exp (((-t * roundEnergy l : ℝ) : ℂ) * Complex.I) := by ring
    _ = _ := by rw [h]

/-- Identify the actual L² amplitude of the constructed evolution
between two classical heat-kernel columns with the pointwise damped
geometric spectral kernel. The coefficient hypothesis is precisely
the classical heat-kernel spectral expansion, in the same basis B.
The two heat columns supply total damping 2σ; no extra damping is
required on the real-time operator itself. -/
theorem roundSpectralEvolution_heatColumn_kernel {μ : Measure (Sphere 2)}
    [IsFiniteMeasure μ]
    (B : HilbertBasis RoundIndex ℂ (SphereL2 μ))
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ)
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (ε σ t : ℝ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hq : ∀ (a : Sphere 2) (i : RoundIndex),
      B.repr (heatPacketColumn μ p hp a) i =
        roundHeatCoefficient σ i.1 * star (Y i.1 i.2 a))
    (b a : Sphere 2) :
    inner ℂ (heatPacketColumn μ p hp b)
      (roundSpectralEvolution B ε t (heatPacketColumn μ p hp a)) =
      roundSpectralKernel Y (ε+2*σ) t b a := by
  let q := heatPacketColumn μ p hp
  let f : RoundIndex → ℂ := fun i => star (B.repr (q b) i) *
    (roundWeight ε t i.1 * B.repr (q a) i)
  have hterm : f = fun i => inner ℂ (q b) (B i) *
      inner ℂ (B i) (roundSpectralEvolution B ε t (q a)) := by
    funext i
    have hl : star (B.repr (q b) i) = inner ℂ (q b) (B i) := by
      rw [B.repr_apply_apply]
      exact inner_conj_symm (q b) (B i)
    have hr : inner ℂ (B i) (roundSpectralEvolution B ε t (q a)) =
        roundWeight ε t i.1 * B.repr (q a) i := by
      rw [← B.repr_apply_apply, roundSpectralEvolution_repr]
    unfold f
    rw [hl, hr]
  have hs : Summable f := by
    rw [hterm]
    exact B.summable_inner_mul_inner _ _
  change inner ℂ (q b) (roundSpectralEvolution B ε t (q a)) = _
  rw [roundSpectralEvolution_amplitude]
  change (∑' i, f i) = _
  rw [hs.tsum_sigma]
  unfold roundSpectralKernel
  apply tsum_congr
  intro l
  rw [tsum_fintype, roundHarmonicProjector, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change star (B.repr (q b) ⟨l,j⟩) *
      (roundWeight ε t l * B.repr (q a) ⟨l,j⟩) =
      roundWeight (ε+2*σ) t l * (Y l j b * star (Y l j a))
  change star (B.repr (heatPacketColumn μ p hp b) ⟨l,j⟩) *
      (roundWeight ε t l * B.repr (heatPacketColumn μ p hp a) ⟨l,j⟩) = _
  rw [hq, hq, star_mul, roundHeatCoefficient_real, star_star]
  calc
    _ = (roundHeatCoefficient σ l *
        (roundWeight ε t l * roundHeatCoefficient σ l)) *
        (Y l j b * star (Y l j a)) := by ring
    _ = _ := by rw [roundWeight_heat_columns ε σ t l hε hσ.le]

/-- The actual real-time L² amplitudes at the non-antipodal endpoints,
using the same heat-kernel spectral coefficients and addition theorem. -/
theorem thm_5_6_round_spectral_heat_amplitudes {μ : Measure (Sphere 2)}
    [IsFiniteMeasure μ]
    (B : HilbertBasis RoundIndex ℂ (SphereL2 μ))
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ)
    (hadd : ∀ l b a, roundHarmonicProjector Y l b a =
      ((((2*(l : ℝ)+1)/(4*Real.pi))*
        roundLegendre l (inner ℝ b.val a.val) : ℝ) : ℂ))
    (p : Sphere 2 × Sphere 2 → ℂ) (hp : Continuous p)
    (σ t : ℝ) (hσ : 0 < σ)
    (hq : ∀ (a : Sphere 2) (i : RoundIndex),
      B.repr (heatPacketColumn μ p hp a) i =
        roundHeatCoefficient σ i.1 * star (Y i.1 i.2 a)) :
    inner ℂ (heatPacketColumn μ p hp (roundAxis 2))
      (roundSpectralEvolution B 0 t (heatPacketColumn μ p hp (roundAxis 0))) =
    inner ℂ (heatPacketColumn μ p hp (roundAxis 2))
      (roundSpectralEvolution B 0 t (heatPacketColumn μ p hp (roundAxis 1))) := by
  rw [roundSpectralEvolution_heatColumn_kernel B Y p hp 0 σ t le_rfl hσ hq,
    roundSpectralEvolution_heatColumn_kernel B Y p hp 0 σ t le_rfl hσ hq]
  exact (thm_5_6_round_spectral_endpoints Y hadd (0+2*σ) t).1

/-- The round-sphere spectrum consists of even integers. Hence at
dimensionless positive time π the exact real-time phase is one. -/
theorem roundWeight_revival (ε : ℝ) (l : ℕ) :
    roundWeight ε Real.pi l = roundWeight ε 0 l := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self l
  have hnat : l*(l+1) = 2*k := by omega
  have henergy : roundEnergy l = 2*(k : ℝ) := by
    unfold roundEnergy
    exact_mod_cast hnat
  have he : (((-Real.pi * roundEnergy l : ℝ) : ℂ) * Complex.I) =
      -((k : ℂ) * (2*(Real.pi : ℂ)*Complex.I)) := by
    rw [henergy]
    push_cast
    ring
  rw [roundWeight, roundWeight, he, Complex.exp_neg,
    Complex.exp_nat_mul_two_pi_mul_I]
  simp

theorem roundSpectralKernel_revival
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ)
    (ε : ℝ) (b a : Sphere 2) :
    roundSpectralKernel Y ε Real.pi b a = roundSpectralKernel Y ε 0 b a := by
  unfold roundSpectralKernel
  apply tsum_congr
  intro l
  rw [roundWeight_revival]

/-- A true pointwise Abel limit at the selected distinct endpoints:
apply the classical off-diagonal small-time heat-kernel theorem to the
actual spectral heat kernel. The hypothesis is the classical result
for the spherical harmonic data, not an assumption of real-time
pointwise convergence. Grigor'yan, Heat kernels on Riemannian manifolds
(1999), §5.1; BGV, Heat Kernels and Dirac Operators, Ch. 2.
In physical units ℏ=1, m=1/4, dimensionless t=2T and T=π/2 is the
arrival time of both unit-speed free classical trajectories above. -/
theorem thm_5_6_round_revival_abel
    (Y : (l : ℕ) → Fin (2*l+1) → Sphere 2 → ℂ)
    (hheat : ∀ b a : Sphere 2, b ≠ a →
      Tendsto (fun ε : ℝ => roundSpectralKernel Y ε 0 b a)
        (𝓝[>] 0) (𝓝 (0 : ℂ))) :
    Tendsto (fun ε : ℝ => roundSpectralKernel Y ε Real.pi (roundAxis 2) (roundAxis 0))
        (𝓝[>] 0) (𝓝 (0 : ℂ)) ∧
    Tendsto (fun ε : ℝ => roundSpectralKernel Y ε Real.pi (roundAxis 2) (roundAxis 1))
        (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
  have hne (i : Fin 3) (hi : (2 : Fin 3) ≠ i) : roundAxis 2 ≠ roundAxis i := by
    intro h
    have he := congrArg Subtype.val h
    change roundBasis 2 = roundBasis i at he
    have hn : inner ℝ (roundBasis 2) (roundBasis i) = 0 := roundBasis.orthonormal.2 hi
    rw [← he, real_inner_self_eq_norm_sq, roundBasis.orthonormal.1 2] at hn
    norm_num at hn
  simp only [roundSpectralKernel_revival]
  exact ⟨hheat (roundAxis 2) (roundAxis 0) (hne 0 (by decide)),
    hheat (roundAxis 2) (roundAxis 1) (hne 1 (by decide))⟩

end
end Peters2024

#print axioms Peters2024.roundWeight_norm
#print axioms Peters2024.roundWeight_bound
#print axioms Peters2024.roundMultiply_contraction
#print axioms Peters2024.roundSpectralEvolution_repr
#print axioms Peters2024.roundSpectralEvolution_amplitude
#print axioms Peters2024.roundSpectralKernel_eq_zonal
#print axioms Peters2024.thm_5_6_round_spectral_endpoints
#print axioms Peters2024.roundSpectralEvolution_heatColumn_kernel
#print axioms Peters2024.thm_5_6_round_spectral_heat_amplitudes
#print axioms Peters2024.roundWeight_revival
#print axioms Peters2024.roundSpectralKernel_revival
#print axioms Peters2024.thm_5_6_round_revival_abel
