import Mathlib
import Manuscript15.ActualSincInnerBound
import Manuscript15.LiteralTruncationGenerator
import Manuscript15.GaussianCoefficientFunctional

noncomputable section
open Set MeasureTheory
open Finset (range)
open Manuscript15.ActualSincInnerBound
open Manuscript15.CentralSlopeGenerators
open Manuscript15.NormalizedGaussianMoments

namespace Manuscript15.UniformPsiAssembly

def D (M : ℝ) : ℝ := moment (M/6) 0
def Psi (M : ℕ) : ℝ := (∫ u : ℝ in Ioi 0, actualKernel M u)/D M

def polyTailConstant : ℝ :=
  ∑ j ∈ range 30, ∑ r ∈ (p j).support,
    |((p j).coeff r:ℝ)| * Manuscript15.NormalizedGaussianMoments.G r *
      2^(r+2)/(2048:ℝ)^j

theorem approx_eq_sum (M : ℝ) (hM : 0<M) (u : ℝ) :
    approxKernel M u =
      ∑ j ∈ range 30,
        Manuscript15.GaussianCoefficientFunctional.kernel (p j) (M/6) u/M^j := by
  unfold approxKernel
  rw [Manuscript15.LiteralTruncationGenerator.truncation_generator M (u^2) hM,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold Manuscript15.GaussianCoefficientFunctional.kernel
  rw [show -M*u^2/6 = -(M/6)*u^2 by ring,
    show M*u^2/6=M/6*u^2 by ring]
  ring

theorem approx_integrable (M : ℝ) (hM : 0<M) :
    IntegrableOn (approxKernel M) (Ioi 0) := by
  rw [show approxKernel M = (fun u => ∑ j ∈ range 30,
    Manuscript15.GaussianCoefficientFunctional.kernel (p j) (M/6) u/M^j)
    from funext (approx_eq_sum M hM)]
  apply integrable_finsetSum
  intro j hj
  exact (Manuscript15.GaussianCoefficientFunctional.kernel_integrable
    (p j) (M/6) (by positivity)).div_const _

theorem approx_integral (M : ℝ) (hM : 0<M) :
    (∫ u : ℝ in Ioi 0, approxKernel M u)/D M =
      ∑ j ∈ range 30, (c j:ℝ)/M^j := by
  have hI (j : ℕ) : IntegrableOn
      (fun u => Manuscript15.GaussianCoefficientFunctional.kernel (p j) (M/6) u/M^j)
      (Ioi 0) :=
    (Manuscript15.GaussianCoefficientFunctional.kernel_integrable
      (p j) (M/6) (by positivity)).div_const _
  rw [show approxKernel M = (fun u => ∑ j ∈ range 30,
    Manuscript15.GaussianCoefficientFunctional.kernel (p j) (M/6) u/M^j)
    from funext (approx_eq_sum M hM), integral_finsetSum _ (fun j _ => hI j),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_div,div_right_comm]
  unfold D
  rw [Manuscript15.GaussianCoefficientFunctional.c_integral j M hM]

/-- Half-line split without double counting an endpoint (Lebesgue singleton mass is zero). -/
theorem split_halfline (g : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (h : IntegrableOn g (Ioi a)) :
    (∫ u in Ioi a, g u) = (∫ u in Ioo a b, g u)+(∫ u in Ioi b, g u) := by
  have he : Ioc a b ∪ Ioi b = Ioi a := by
    ext u
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h'|h')
      · exact h'.1
      · exact hab.trans h'
    · intro hu
      by_cases hu' : u≤b
      · exact Or.inl ⟨hu,hu'⟩
      · exact Or.inr (lt_of_not_ge hu')
  have hd : Disjoint (Ioc a b) (Ioi b) := by
    rw [Set.disjoint_left]
    intro u hu hv
    exact (not_lt_of_ge hu.2) hv
  rw [← he, setIntegral_union hd measurableSet_Ioi
    (h.mono_set (fun u hu => hu.1)) (h.mono_set (fun u hu => hab.trans hu)),
    integral_Ioc_eq_integral_Ioo]

theorem actual_integrable (M : ℕ) (hM : 3<M) :
    IntegrableOn (actualKernel M) (Ioi 0) := by
  have h1 : IntegrableOn (actualKernel M) (Ioc 0 Real.pi) :=
    ((actual_continuous M).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (actualKernel M) (Ioi Real.pi) := by
    have hm : (3:ℝ)<M := by exact_mod_cast hM
    have ha : (2:ℝ)-(M:ℝ)< -1 := by linarith
    have hi := integrableOn_Ioi_rpow_of_lt ha Real.pi_pos
    apply hi.mono' (actual_continuous M).aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun u hu => by
      have hu0 := Real.pi_pos.trans hu
      rw [Real.norm_eq_abs]
      unfold actualKernel
      rw [abs_mul,abs_of_nonneg (sq_nonneg u),abs_pow]
      exact Manuscript15.SincExterior.sinc_integrand_le M u hu0)
  have he : Ioc (0:ℝ) Real.pi ∪ Ioi Real.pi = Ioi 0 := by
    ext u
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact Real.pi_pos.trans h
    · intro h
      by_cases hu : u≤Real.pi
      · exact Or.inl ⟨h,hu⟩
      · exact Or.inr (lt_of_not_ge hu)
  rw [← he]
  exact h1.union h2

/-- The signed Gaussian polynomial exterior is bounded term by term with its exact coefficients.
The half-scale bound is supplied by the separately audited NormalizedExterior module. -/
theorem approx_exterior (M : ℝ) (hM : 2048≤M)
    (hHalf : ∀ r : ℕ,
      (∫ u : ℝ in Ioi 1, Manuscript15.SincExterior.gaussianKernel (M/6) r u) ≤
        Real.exp (-M/12)*2^(r+2)*moment (M/6) r) :
    |∫ u : ℝ in Ioi 1, approxKernel M u| ≤
      Real.exp (-M/12)*D M*polyTailConstant := by
  have hp : 0<M := by linarith
  let K (j r : ℕ) (u : ℝ) := ((p j).coeff r:ℝ)*(M/6)^r/M^j *
    Manuscript15.SincExterior.gaussianKernel (M/6) r u
  have he (u : ℝ) : approxKernel M u =
      ∑ j ∈ range 30, ∑ r ∈ (p j).support, K j r u := by
    rw [approx_eq_sum M hp]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Manuscript15.GaussianCoefficientFunctional.kernel_expansion,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r hr
    unfold K
    ring
  have hI (j r : ℕ) : IntegrableOn (K j r) (Ioi 1) :=
    ((Manuscript15.SincExterior.gaussianKernel_integrable (M/6) (by positivity) r).mono_set
      (fun u hu => lt_trans (by norm_num : (0:ℝ)<1) hu)).const_mul _
  have hJ (j : ℕ) : IntegrableOn (fun u => ∑ r ∈ (p j).support,K j r u) (Ioi 1) :=
    integrable_finsetSum _ (fun r _ => hI j r)
  rw [show approxKernel M = (fun u => ∑ j ∈ range 30,∑ r ∈ (p j).support,K j r u) from funext he,
    integral_finsetSum _ (fun j _ => hJ j)]
  simp_rw [integral_finsetSum _ (fun r _ => hI _ r)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold polyTailConstant
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  unfold K
  rw [integral_const_mul,abs_mul,abs_div,abs_mul,abs_of_pos (pow_pos (by positivity : 0<M/6) _),
    abs_of_pos (pow_pos hp _)]
  have hnon : 0≤∫ u : ℝ in Ioi 1, Manuscript15.SincExterior.gaussianKernel (M/6) r u := by
    apply integral_nonneg_of_ae
    change ∀ᵐ u ∂(volume.restrict (Set.Ioi (1:ℝ))), 0 ≤ Manuscript15.SincExterior.gaussianKernel (M/6) r u
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ (fun u hu => by
      have hu0 : 0<u := lt_trans (by norm_num : (0:ℝ)<1) hu
      unfold Manuscript15.SincExterior.gaussianKernel
      positivity)
  rw [abs_of_nonneg hnon]
  refine (mul_le_mul_of_nonneg_left (hHalf r) (by positivity)).trans ?_
  have hm := (div_eq_iff (ne_of_gt (moment_pos (M/6) (by positivity) 0))).mp
    (moment_normalized (M/6) (by positivity) r)
  rw [hm, show (1/(M/6))^r = 1/(M/6)^r by rw [div_pow, one_pow]]
  have heq :
      |((p j).coeff r:ℝ)| * (M/6)^r/M^j*
        (Real.exp (-M/12)*2^(r+2)*(1/(M/6)^r*Manuscript15.NormalizedGaussianMoments.G r*moment (M/6) 0))
       = (Real.exp (-M/12)*D M)*
          (|((p j).coeff r:ℝ)| * Manuscript15.NormalizedGaussianMoments.G r*2^(r+2)/M^j) := by
    unfold D
    field_simp [ne_of_gt hp]
    <;> ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (moment_pos (M/6) (by positivity) 0).le)
  exact div_le_div_of_nonneg_left (by unfold Manuscript15.NormalizedGaussianMoments.G; positivity)
    (by positivity) (pow_le_pow_left₀ (by norm_num) hM j)

/-- Assemble the actual normalized sinc integral with its polynomial approximation.
The two explicit exterior bounds and the half-scale moment bound are separate named
obligations, already addressed by PR 1070. No final numerical constant is assumed here. -/
theorem uniform_Psi (M : ℕ) (hM : 2048≤M) (he : Even M)
    (hL : (∫ u : ℝ in Ioo 1 Real.pi, actualKernel M u) ≤
      4*Real.exp (-(M:ℝ)/12)*D M)
    (hF : (∫ u : ℝ in Ioi Real.pi, actualKernel M u) ≤
      Real.exp (-(M:ℝ)/12)*D M)
    (hHalf : ∀ r : ℕ,
      (∫ u : ℝ in Ioi 1, Manuscript15.SincExterior.gaussianKernel ((M:ℝ)/6) r u) ≤
      Real.exp (-(M:ℝ)/12)*2^(r+2)*moment ((M:ℝ)/6) r) :
    |Psi M-∑ j ∈ range 30,(c j:ℝ)/(M:ℝ)^j| ≤
      Manuscript15.InnerGaussianRemainder.A Manuscript15.LogCoeffMajorant.beta
        Manuscript15.LogCoeffMajorant.U/(M:ℝ)^30 +
        (5+polyTailConstant)*Real.exp (-(M:ℝ)/12) := by
  have hm : (2048:ℝ)≤M := by exact_mod_cast hM
  have hp : (0:ℝ)<M := by linarith
  have hd : 0<D M := moment_pos _ (by positivity) 0
  have hA := actual_integrable M (by omega)
  have hP := approx_integrable M hp
  have hsplit := split_halfline (actualKernel M) 0 1 (by norm_num) hA
  have hsplit2 := split_halfline (actualKernel M) 1 Real.pi
    (by linarith [Real.pi_gt_three]) (hA.mono_set (fun u hu => lt_trans (by norm_num : (0:ℝ)<1) hu))
  have hsplitP := split_halfline (approxKernel M) 0 1 (by norm_num) hP
  have hinner := actual_inner_bound M (by omega)
  have hpoly := approx_exterior M hm hHalf
  have hn (s : Set ℝ) : 0≤∫ u in s, actualKernel M u := by
    apply integral_nonneg
    intro u
    unfold actualKernel
    exact mul_nonneg (sq_nonneg _) (he.pow_nonneg _)
  unfold Psi
  rw [← approx_integral M hp, ← sub_div, abs_div, abs_of_pos hd,
    hsplit, hsplit2, hsplitP]
  apply (div_le_iff₀ hd).2
  have h := abs_add_le
    ((∫ u : ℝ in Ioo 0 1, actualKernel M u)-(∫ u : ℝ in Ioo 0 1, approxKernel M u))
    ((∫ u : ℝ in Ioo 1 Real.pi, actualKernel M u)+(∫ u : ℝ in Ioi Real.pi, actualKernel M u)-
      (∫ u : ℝ in Ioi 1, approxKernel M u))
  have htail := abs_add_le
    ((∫ u : ℝ in Ioo 1 Real.pi, actualKernel M u)+(∫ u : ℝ in Ioi Real.pi, actualKernel M u))
    (-(∫ u : ℝ in Ioi 1, approxKernel M u))
  rw [← sub_eq_add_neg, abs_neg] at htail
  rw [abs_of_nonneg (add_nonneg (hn (Ioo 1 Real.pi)) (hn (Ioi Real.pi)))] at htail
  have hinner' : |(∫ u : ℝ in Ioo 0 1, actualKernel M u)-(∫ u : ℝ in Ioo 0 1, approxKernel M u)| ≤
      D M/(M:ℝ)^30*Manuscript15.InnerGaussianRemainder.A Manuscript15.LogCoeffMajorant.beta Manuscript15.LogCoeffMajorant.U := hinner
  have hsum := h.trans (add_le_add hinner' (htail.trans (add_le_add (add_le_add hL hF) hpoly)))
  convert hsum using 1 <;> ring

end Manuscript15.UniformPsiAssembly

#print axioms Manuscript15.UniformPsiAssembly.approx_eq_sum
#print axioms Manuscript15.UniformPsiAssembly.approx_integrable
#print axioms Manuscript15.UniformPsiAssembly.approx_integral
#print axioms Manuscript15.UniformPsiAssembly.split_halfline
#print axioms Manuscript15.UniformPsiAssembly.actual_integrable
#print axioms Manuscript15.UniformPsiAssembly.approx_exterior
#print axioms Manuscript15.UniformPsiAssembly.uniform_Psi
