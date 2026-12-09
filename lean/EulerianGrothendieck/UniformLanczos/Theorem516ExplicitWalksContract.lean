import UniformLanczos.Theorem516Contract20261205
import UniformLanczos.Theorem516WalkCoefficientTransfer20261208
import UniformLanczos.ActualFrozenHolomorphicDomain20261208
import UniformLanczos.ActualFourierCauchy20261205
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Finset MeasureTheory Filter Metric
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.Theorem516Contract20261205
open EulerianBridge.Saddle
open EulerianBridge.Saddle.ActualCanonicalDerivativeCoefficients20261204
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.ActualAffineResponse20261205
open UniformLanczos.ActualLocalizedAffine20261205
namespace UniformLanczos.Theorem516ExplicitWalksContract

/-- Phi_q in the explicit-coefficient remark after Theorem 5.16. -/
def phi (q : ℕ) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ u in (0:ℝ)..(Real.pi/2),
    x*Real.sin u*canonicalF q (x*Real.sin u)

/-- Actual frozen Fourier response A_f0, not a formal coefficient. -/
def frozenResponse (b : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
    canonicalF 0 (2*b*Real.cos u)*Real.cos u

def eulerDerivative (F : ℝ → ℝ) (b : ℝ) : ℝ := b*deriv F b

def spatialSecond (b : Profiles) (a : ℝ) : ℝ :=
  let x := b 0 a
  let A := frozenResponse
  let E := eulerDerivative
  iteratedDeriv 2 (b 0) a/12 * (E (E A) x - A x) +
    (deriv (b 0) a)^2/(24*x) *
      (E (E (E A)) x - E (E A) x - E A x + A x)

def numeratorTwo (b : Profiles) (a : ℝ) : ℝ :=
  2*iteratedDeriv 2 UniformLanczos.Profile.H (2*b 0 a)*(b 1 a)^2 +
    2*deriv (phi 1) (2*b 0 a)*b 1 a + phi 2 (2*b 0 a) +
    spatialSecond b a

/-- The exact two analytic transport identities that are still required.
They concern the actual recursive contour coefficient, not an arbitrary
functional selected to agree with the displayed formula. -/
def ContourIdentification (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) : Prop :=
  ∀ a > 0,
    b 0 a * actualG f γ (withoutTop b 1) a 1 = phi 1 (2*b 0 a) ∧
    b 0 a * actualG f γ (withoutTop b 2) a 2 +
      b 1 a * actualG f γ b a 1 = numeratorTwo b a

def ExplicitFormulae (b : Profiles) : Prop :=
  ∀ a > 0,
    b 1 a = -(phi 1 (2*b 0 a))/(2*deriv UniformLanczos.Profile.H (2*b 0 a)) ∧
    b 2 a = -(numeratorTwo b a)/(2*deriv UniformLanczos.Profile.H (2*b 0 a))

/-- Once the analytic walk-to-contour identities are established,
the literal recursion gives the two displayed coefficients.
This does not assert the analytic identities themselves. -/
theorem recursion_to_explicit (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (hc : ContourIdentification b f γ) : ExplicitFormulae b := by
  intro a ha
  obtain ⟨h1,h2⟩ := hc a ha
  have hr := hp.2.2.2.2.2.2
  have hfirst := (hr a ha 0 (by omega)).2
  have hsecond := (hr a ha 1 (by omega)).2
  constructor
  · simp only [zero_add, Finset.range_zero, Finset.sum_empty, add_zero] at hfirst
    rw [h1] at hfirst
    exact hfirst
  · norm_num [Finset.sum_range_succ] at hsecond
    calc
      b 2 a = _ := hsecond
      _ = -(numeratorTwo b a)/(2*deriv UniformLanczos.Profile.H (2*b 0 a)) := by
        rw [← h2]
        congr 1 <;> ring

/-- First-order spatial cancellation in the literal Freud product with
the top profile removed. This is the actual open-walk coefficient, not
an assumed contour identification. -/
theorem freud_open_first_withoutTop {n : ℕ}
    [Nonempty (UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1)]
    (hn : 0 < n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    b 0 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          (withoutTop b 1) a (-1) 1 w).coeff 1) = 0 := by
  have h0 : withoutTop b 1 0 a ≠ 0 := by simpa [withoutTop] using hb
  rw [UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_first
    hn (withoutTop b 1) a h0]
  simp [withoutTop]

/-- The second-order Freud coefficient of a single open-walk monomial.
The external first-order bond is included, so the constant-bond
quadratic weight is n(n+1)/2, rather than n(n-1)/2. The top profile
is removed only in the second-order coefficient. -/
theorem freud_open_second_withoutTop {n : ℕ}
    [Nonempty (UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1)]
    (hn : 1 < n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    b 0 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          (withoutTop b 2) a (-1) 2 w).coeff 2) +
    b 1 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          b a (-1) 1 w).coeff 1) =
      (b 0 a)^n *
        (((n:ℝ)*((n:ℝ)+1)/2)*(b 1 a)^2/(b 0 a) +
          iteratedDeriv 2 (b 0) a/12*((n:ℝ)^2-1) +
          (deriv (b 0) a)^2/(24*b 0 a)*((n:ℝ)-1)*((n:ℝ)^2-1)) := by
  have h0 : withoutTop b 2 0 a ≠ 0 := by simpa [withoutTop] using hb
  rw [UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_second
    hn (withoutTop b 2) a h0,
    UniformLanczos.Theorem516WalkCoefficientTransfer20261208.open_first
      (show 0 < n by omega) b a hb]
  norm_num [withoutTop]
  field_simp [hb] <;> ring

/-- The literal frozen kernel depends only on the difference of its
lattice indices. This is an identity of the defining Fourier integrals. -/
theorem walks_frozen_difference (x : ℝ) (z : ℂ) (i j k l : ℤ)
    (h : i-j = k-l) :
    frozenKernel x z i j = frozenKernel x z k l := by
  unfold frozenKernel
  rw [h]

/-- The two spatial terms of the first resolvent insertion, indexed
by the two choices of a nearest-neighbor bond. -/
def walksSpatialTerm (x : ℝ) (z : ℂ) (e m : ℤ) : ℂ :=
  frozenKernel x z 0 m * ((((m+e:ℤ):ℝ):ℂ) *
    frozenKernel x z (m+2*e-1) (-1))

theorem walks_spatial_reflection (x : ℝ) (z : ℂ) (e m : ℤ) :
    walksSpatialTerm x z e (-m-2*e) = -walksSpatialTerm x z e m := by
  unfold walksSpatialTerm
  rw [walks_frozen_difference x z 0 (-m-2*e) (m+2*e-1) (-1) (by omega),
    walks_frozen_difference x z (-m-2*e+2*e-1) (-1) 0 m (by omega)]
  push_cast
  ring

/-- Cancellation on the whole lattice, by the reflection of each
individual summand. This uses the actual kernel and not a polynomial
approximation or a finite-dimensional Jacobi operator. -/
theorem walks_spatial_tsum_zero (x : ℝ) (z : ℂ) (e : ℤ) :
    (∑' m : ℤ, walksSpatialTerm x z e m) = 0 := by
  let R : ℤ ≃ ℤ :=
    ⟨fun m => -m-2*e, fun m => -m-2*e,
      by intro m; dsimp; omega, by intro m; dsimp; omega⟩
  have he := R.tsum_eq (walksSpatialTerm x z e)
  change (∑' m : ℤ, walksSpatialTerm x z e (-m-2*e)) =
    ∑' m : ℤ, walksSpatialTerm x z e m at he
  simp_rw [walks_spatial_reflection] at he
  rw [tsum_neg] at he
  have hh : (2:ℂ)*(∑' m : ℤ, walksSpatialTerm x z e m) = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

/-- Each reflected term is individually absolutely summable on the
actual frozen exterior. Thus splitting the insertion into its two
nearest-neighbor contributions does not use a totalized divergent sum. -/
theorem walks_spatial_summable (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (e : ℤ) (he : |(e:ℝ)| ≤ 1) :
    Summable (walksSpatialTerm x z e) := by
  obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ := frozen_local_decay x hx hx2 z hz
  have hU' (i j : ℤ) : ‖frozenKernel x z i j‖ ≤ A := by
    have hh : Real.exp (-c*d i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (d_nonneg i j)])
    exact (hK z hzU i j).trans (by simpa using mul_le_mul_of_nonneg_left hh hA)
  have hs : Summable (fun m : ℤ => (A^2*C c 1)*((1+d 0 m)^2)⁻¹) :=
    (shifted_envelope_summable 0).mul_left _
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro m
  have hm : |((m+e:ℤ):ℝ)| ≤ 1+|(m:ℝ)| := by
    rw [Int.cast_add]
    have hh := abs_add_le (m:ℝ) (e:ℝ)
    linarith
  have hk : ‖frozenKernel x z 0 m‖ ≤ A*Real.exp (-c*|(m:ℝ)|) := by
    simpa only [d,Int.cast_zero,zero_sub,abs_neg] using hK z hzU 0 m
  unfold walksSpatialTerm
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (A*Real.exp (-c*|(m:ℝ)|)) * ((1+|(m:ℝ)|)*A) := by
      apply mul_le_mul hk _ (by positivity) (by positivity)
      exact mul_le_mul hm (hU' (m+2*e-1) (-1)) (norm_nonneg _) (by positivity)
    _ = A^2*((1+|(m:ℝ)|)*Real.exp (-c*|(m:ℝ)|)) := by ring
    _ ≤ A^2*(C c 1*((1+|(m:ℝ)|)^2)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      simpa only [pow_one] using weighted_exp_bound c _ hc (abs_nonneg (m:ℝ)) 1
    _ = _ := by simp only [d,Int.cast_zero,zero_sub,abs_neg]; ring

/-- The first top-removed jet at the literal open entry vanishes on
the entire frozen exterior. This is the spatial cancellation inside
the contour integrand, prior to applying scalar Cauchy evaluation. -/
theorem walks_first_jet_withoutTop_zero (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) :
    resolventJet (withoutTop b 1) a z 1 0 (-1) = 0 := by
  let x := b 0 a
  let p := deriv (b 0) a
  have hF := walks_spatial_summable x h0 h1 z hz 0 (by norm_num)
  have hG := walks_spatial_summable x h0 h1 z hz 1 (by norm_num)
  have hj (m : ℤ) : bondJet (withoutTop b 1) a 1 m = (m:ℝ)*p := by
    rw [UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_one]
    simp [withoutTop,p]
  calc
    _ = ∑' m : ℤ, (p:ℂ)*(walksSpatialTerm x z 0 m + walksSpatialTerm x z 1 m) := by
      have hjet : resolventJet (withoutTop b 1) a z 1 0 (-1) =
          resolventStep (withoutTop b 1) a z 1
            (frozenKernel (withoutTop b 1 0 a) z) 0 (-1) := by
        rw [resolventJet]
        let g : Fin 1 → ℂ := fun k =>
          resolventStep (withoutTop b 1) a z (k.val+1)
            (resolventJet (withoutTop b 1) a z (0-k.val)) 0 (-1)
        change (∑ k : Fin 1, g k) = _
        calc
          _ = g 0 := Fin.sum_univ_one g
          _ = _ := by
            change resolventStep (withoutTop b 1) a z 1
              (resolventJet (withoutTop b 1) a z 0) 0 (-1) = _
            rw [resolvent_zero]
      rw [hjet]
      unfold resolventStep
      apply tsum_congr
      intro m
      rw [hj m,hj (m+1)]
      simp [walksSpatialTerm,withoutTop,x] <;> push_cast <;> ring
    _ = (p:ℂ)*((∑' m : ℤ, walksSpatialTerm x z 0 m) +
      (∑' m : ℤ, walksSpatialTerm x z 1 m)) := by
      rw [tsum_mul_left,hF.tsum_add hG]
    _ = 0 := by rw [walks_spatial_tsum_zero,walks_spatial_tsum_zero]; simp

/-- The existing leading-profile identity puts the actual spectral
band strictly inside the canonical real interval. -/
theorem walks_actual_band (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ) (ha : 0 < a) :
    0 < b 0 a ∧ b 0 a < 1/4 := by
  rw [hp.2.1 a ha, ← leading_sqrt ha]
  exact UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds ha

/-- On the literal admissible contour the first jet with its top
coefficient removed contributes only the frozen f_1 entry. No
interchange of infinite sums with the contour integral is needed. -/
theorem walks_first_contour_reduction (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ) (ha : 0 < a) :
    contourG f γ (withoutTop b 1) a 1 =
      UniformLanczos.ActualFourierCauchy20261205.contourApply (f 1) (γ a)
        (UniformLanczos.ActualFourierCauchy20261205.multiplierEntry (b 0 a) 1
          UniformLanczos.ActualFourierCauchy20261205.mode) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hdom (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      γ a t ∈ frozenDomain (b 0 a) := by
    intro hz
    obtain ⟨y,hy,he⟩ := hz
    exact (hpath t ht).2 y hy he.symm
  unfold contourG UniformLanczos.ActualFourierCauchy20261205.contourApply
    UniformLanczos.ActualFourierCauchy20261205.contourNorm
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
  have hz := walks_first_jet_withoutTop_zero b a hb.le
    (by linarith) (γ a t) (hdom t ht')
  have hbase : withoutTop b 1 0 a = b 0 a := by simp [withoutTop]
  change
    (∑ k ∈ Finset.range (1+1), f k (γ a t) *
      resolventJet (withoutTop b 1) a (γ a t) (1-k) 0 (-1)) * deriv (γ a) t =
      f 1 (γ a t) *
        UniformLanczos.ActualFourierCauchy20261205.multiplierEntry (b 0 a) 1
          UniformLanczos.ActualFourierCauchy20261205.mode (γ a t) * deriv (γ a) t
  have hsum : (∑ k ∈ Finset.range (1+1), f k (γ a t) *
      resolventJet (withoutTop b 1) a (γ a t) (1-k) 0 (-1)) =
      f 1 (γ a t) * frozenKernel (b 0 a) (γ a t) 0 (-1) := by
    norm_num [Finset.sum_range_succ, hz, resolvent_zero, hbase]
  rw [hsum, UniformLanczos.ActualFourierCauchy20261205.frozen_entry_multiplier]

/-- The scalar Fourier-Cauchy exchange is justified on the actual
compact contour rectangle, for every finite pole order and continuous
angular weight. No product-integrability assumption is added. -/
theorem walks_cauchy_product_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (p : ℕ) (w : ℝ → ℂ)
    (hw : Continuous w) :
    IntegrableOn
      (Function.uncurry (fun (t θ : ℝ) =>
        (contourNorm*f k (γ a t)*deriv (γ a) t)*
          (fourierNorm*(w θ/(γ a t-symbol (b 0 a) θ)^p))))
      (uIoc (0:ℝ) 1 ×ˢ uIoc (-Real.pi) Real.pi) volume := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  let K : Set (ℝ × ℝ) := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hγ : Continuous (fun v : ℝ × ℝ => γ a v.1) :=
    hcd.continuous.comp continuous_fst
  have hfγ : ContinuousOn (fun v : ℝ × ℝ => f k (γ a v.1)) K :=
    (hf k hk).continuousOn.comp hγ.continuousOn
      (fun v hv => (hpath v.1 hv.1).1)
  have hd : Continuous (fun v : ℝ × ℝ => deriv (γ a) v.1) :=
    (hcd.continuous_deriv (by norm_num)).comp continuous_fst
  have hsym : Continuous (fun v : ℝ × ℝ => symbol (b 0 a) v.2) := by
    unfold symbol
    fun_prop
  have hden : ∀ v ∈ K, (γ a v.1-symbol (b 0 a) v.2)^p ≠ 0 := by
    intro v hv
    have hdom : γ a v.1 ∈ frozenDomain (b 0 a) := by
      intro hz
      obtain ⟨y,hy,he⟩ := hz
      exact (hpath v.1 hv.1).2 y hy he.symm
    exact pow_ne_zero _ (sub_ne_zero.mpr
      (frozen_domain_avoids_symbol (b 0 a) hb.le (γ a v.1) hdom v.2))
  have hnum : Continuous (fun v : ℝ × ℝ => w v.2) :=
    hw.comp continuous_snd
  have hc : ContinuousOn
      (Function.uncurry (fun (t θ : ℝ) =>
        (contourNorm*f k (γ a t)*deriv (γ a) t)*
          (fourierNorm*(w θ/(γ a t-symbol (b 0 a) θ)^p)))) K := by
    change ContinuousOn (fun v : ℝ × ℝ =>
      (contourNorm*f k (γ a v.1)*deriv (γ a) v.1)*
        (fourierNorm*(w v.2/(γ a v.1-symbol (b 0 a) v.2)^p))) K
    exact ((continuousOn_const.mul hfγ).mul hd.continuousOn).mul
      (continuousOn_const.mul
        (hnum.continuousOn.div (((hγ.sub hsym).pow p).continuousOn) hden))
  have hKcompact : IsCompact K := by
    dsimp only [K]
    exact isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn _ K volume :=
    hc.integrableOn_compact hKcompact
  apply hi.mono_set
  intro v hv
  exact ⟨by simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using
      (uIoc_subset_uIcc hv.1),
    by simpa only [uIcc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
      using (uIoc_subset_uIcc hv.2)⟩

/-- The actual first contour coefficient is now a single angular
integral of the scalar Cauchy transform. Fubini's analytic hypotheses
have been discharged by the admissible contour itself. -/
theorem walks_first_cauchy_exchange (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) :
    contourG f γ (withoutTop b 1) a 1 =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        mode θ * scalarCauchy (f 1) (γ a) (b 0 a) θ 1 := by
  rw [walks_first_contour_reduction b f γ hp a ha]
  apply literal_cauchy_exchange
  exact walks_cauchy_product_integrable b f γ hp a ha 1 (by omega) 1 mode
    (by unfold mode; fun_prop)

/-- On the actual frozen exterior the full first open jet is exactly
the constant-bond response. The spatial part was already cancelled by
the certified reflection theorem. -/
theorem walks_first_jet_affine (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) :
    resolventJet b a z 1 0 (-1) =
      (b 1 a:ℂ)*shiftResponse (b 0 a) z 0 (-1) := by
  have hbase : withoutTop b 1 0 a = b 0 a := by simp [withoutTop]
  have hp : ∀ k < 0+1, b k = withoutTop b 1 k := by
    intro k hk
    have he : k = 0 := by omega
    subst k
    simp [withoutTop]
  obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ :=
    frozen_local_decay (b 0 a) h0 h1 z hz
  have hs := actual_top_term_summable b a z 1 (-1) A c hA hc (hK z hzU)
  have ht := actual_top_term_summable (withoutTop b 1) a z 1 (-1) A c hA hc
    (by simpa only [hbase] using hK z hzU)
  have he := resolvent_top_affine b (withoutTop b 1) a z 0 0 (-1) hp hs ht
  rw [walks_first_jet_withoutTop_zero b a h0 h1 z hz, sub_zero] at he
  simpa [withoutTop] using he

/-- Every angular spectral parameter lies in the actual frozen band,
which is strictly inside the canonical real interval. -/
theorem walks_symbol_band (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a θ : ℝ) (ha : 0 < a) :
    2*b 0 a*Real.cos θ ∈ Set.Icc (-2*b 0 a) (2*b 0 a) ∧
    2*b 0 a*Real.cos θ ∈ Set.Ioo (-(1/2):ℝ) (1/2) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  have hc : 0 ≤ 2*b 0 a := by positivity
  have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hc
  have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hc
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- The pole-subtracted scalar integrand is holomorphic on the actual
admissible neighborhood. Apply the existing removable-singularity
theorem rather than reproving it. -/
theorem walks_cauchy_regular_part (U : Set ℂ) (hU : IsOpen U)
    (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g U) (w : ℂ) (hw : w ∈ U) :
    DifferentiableOn ℂ (dslope g w) U :=
  (Complex.differentiableOn_dslope (hU.mem_nhds hw)).mpr hg.differentiableOn

/-- Separate the index-one singular term from the holomorphic
remainder on the actual parametrized contour, with both integrals
proved integrable. The vanishing of the remaining closed integral
is a separate obligation, not an assumed Cauchy evaluation. -/
theorem walks_scalar_cauchy_remainder (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (θ : ℝ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ 1 =
      (canonicalF k (2*b 0 a*Real.cos θ):ℂ) +
        contourNorm * (∫ t in (0:ℝ)..1,
          dslope (f k) (symbol (b 0 a) θ) (γ a t)*deriv (γ a) t) := by
  obtain ⟨hy,hy'⟩ := walks_symbol_band b f γ hp a θ ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  let y : ℝ := 2*b 0 a*Real.cos θ
  let w : ℂ := (y:ℂ)
  have hw : w ∈ U := hband y hy
  have hd := walks_cauchy_regular_part U hU (f k) (hf k hk) w hw
  have hcanonical : f k w = (canonicalF k y:ℂ) :=
    hp.2.2.1 k hk y hy'
  have hidx := hindex y hy
  have hmap : MapsTo (γ a) (Set.Icc (0:ℝ) 1) U :=
    fun t ht => (hpath t ht).1
  have hreg : ContinuousOn (fun t => dslope (f k) w (γ a t) *
      deriv (γ a) t) (Set.Icc (0:ℝ) 1) :=
    (hd.continuousOn.comp hcont hmap).mul
      (hcd.continuous_deriv (by norm_num)).continuousOn
  have hi : IntervalIntegrable (fun t => dslope (f k) w (γ a t) *
      deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hreg
  have hj : IntervalIntegrable (fun t => f k w *
      ((γ a t-w)⁻¹*deriv (γ a) t)) volume 0 1 :=
    hidx.1.const_mul _
  have he : (∫ t in (0:ℝ)..1, (f k (γ a t)/(γ a t-w))*deriv (γ a) t) =
      ∫ t in (0:ℝ)..1, f k w*((γ a t-w)⁻¹*deriv (γ a) t) +
        dslope (f k) w (γ a t)*deriv (γ a) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hn : γ a t ≠ w := (hpath t ht').2 y hy
    change (f k (γ a t)/(γ a t-w))*deriv (γ a) t =
      f k w*((γ a t-w)⁻¹*deriv (γ a) t) +
        dslope (f k) w (γ a t)*deriv (γ a) t
    rw [dslope_of_ne (f k) hn]
    simp only [slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv]
    ring
  unfold scalarCauchy
  simp only [pow_one]
  change contourNorm * (∫ t in (0:ℝ)..1,
    (f k (γ a t)/(γ a t-w))*deriv (γ a) t) =
      (canonicalF k y:ℂ) + contourNorm * (∫ t in (0:ℝ)..1,
        dslope (f k) w (γ a t)*deriv (γ a) t)
  rw [he, intervalIntegral.integral_add hj hi, intervalIntegral.integral_const_mul]
  have hnorm : contourNorm * (∫ t in (0:ℝ)..1,
      (γ a t-w)⁻¹*deriv (γ a) t) = 1 := hidx.2
  rw [mul_add, mul_left_comm contourNorm (f k w), hnorm, mul_one, hcanonical]

/-- The second top-removed jet uses the same first-order open entry as
the full profile. This follows from the certified prefix theorem,
before any analytic transport at order two. -/
theorem walks_second_prefix_first (b : Profiles) (a : ℝ) (z : ℂ) :
    resolventJet (withoutTop b 2) a z 1 0 (-1) =
      resolventJet b a z 1 0 (-1) := by
  rw [resolvent_prefix (withoutTop b 2) b a z 1 (by
    intro l hl
    have hne : l ≠ 2 := by omega
    simp [withoutTop,hne])]

/-- The straight segment from the reference point to a point of the
admissible convex domain stays in that domain. -/
theorem walks_segment_mem (U : Set ℂ) (hconv : Convex ℝ U)
    (w u : ℂ) (hw : w ∈ U) (hu : u ∈ U) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    w+(t:ℂ)*(u-w) ∈ U := by
  have h := hconv.add_smul_sub_mem hw hu ht
  simpa only [Complex.real_smul] using h

/-- Apply Mathlib's dominated differentiation and fundamental theorem
to the straight-segment primitive on the *given* open convex
neighborhood. The compact bound is local in the endpoint, not a
global boundedness assumption on the holomorphic function. -/
theorem walks_convex_primitive (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (w : ℂ) (hw : w ∈ U) :
    ∃ P : ℂ → ℂ, ∀ z ∈ U, HasDerivAt P (g z) z := by
  let L : ℂ → ℝ → ℂ := fun u t => w+(t:ℂ)*(u-w)
  let F : ℂ → ℝ → ℂ := fun u t => (u-w)*g (L u t)
  let D : ℂ → ℝ → ℂ := fun u t =>
    g (L u t)+(u-w)*((t:ℂ)*deriv g (L u t))
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  refine ⟨fun u => ∫ t, F u t ∂μ, ?_⟩
  intro z hz
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU z hz
  let ε := r/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsub : Metric.closedBall z ε ⊆ U :=
    (Metric.closedBall_subset_ball (show ε < r by dsimp [ε]; linarith)).trans hball
  let K : Set (ℂ × ℝ) := Metric.closedBall z ε ×ˢ Set.Icc 0 1
  have hK : IsCompact K := by
    dsimp only [K]
    exact (isCompact_closedBall z ε).prod isCompact_Icc
  have hm (u : ℂ) (hu : u ∈ U) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      L u t ∈ U := walks_segment_mem U hconv w u hw hu t ht
  have hL : Continuous (fun v : ℂ × ℝ => L v.1 v.2) := by
    dsimp only [L]
    fun_prop
  have hmap : MapsTo (fun v : ℂ × ℝ => L v.1 v.2) K U :=
    fun v hv => hm v.1 (hsub hv.1) v.2 hv.2
  have hD : ContinuousOn (fun v : ℂ × ℝ => D v.1 v.2) K := by
    have h1 := hg.continuousOn.comp hL.continuousOn hmap
    have h2 := (hg.deriv hU).continuousOn.comp hL.continuousOn hmap
    have hu : Continuous (fun v : ℂ × ℝ => v.1-w) := by fun_prop
    have ht : Continuous (fun v : ℂ × ℝ => (v.2:ℂ)) := by fun_prop
    exact h1.add (hu.continuousOn.mul (ht.continuousOn.mul h2))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hD
  have hFcont (u : ℂ) (hu : u ∈ U) :
      ContinuousOn (F u) (Set.Icc (0:ℝ) 1) := by
    have hc : Continuous (L u) := by dsimp only [L]; fun_prop
    exact continuousOn_const.mul
      (hg.continuousOn.comp hc.continuousOn (hm u hu))
  have hFint (u : ℂ) (hu : u ∈ U) : Integrable (F u) μ := by
    have hi : IntervalIntegrable (F u) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hFcont u hu
    exact hi.1
  have hDcont : ContinuousOn (D z) (Set.Icc (0:ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => (z,t)) := by fun_prop
    exact hD.comp hc.continuousOn
      (fun t ht => ⟨Metric.mem_closedBall_self hε.le,ht⟩)
  have hDi : IntervalIntegrable (D z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using hDcont
  have hDm : AEStronglyMeasurable (D z) μ := hDi.1.aestronglyMeasurable
  have hFm : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable (F u) μ := by
    filter_upwards [hU.mem_nhds hz] with u hu
    exact (hFint u hu).aestronglyMeasurable
  have htmem : ∀ᵐ t ∂μ, t ∈ Set.Ioc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball z ε, ‖D u t‖ ≤ |M| := by
    filter_upwards [htmem] with t ht
    intro u hu
    exact (hM (u,t) ⟨Metric.ball_subset_closedBall hu,ht.1.le,ht.2⟩).trans
      (le_abs_self M)
  have hdiff : ∀ᵐ t ∂μ, ∀ u ∈ Metric.ball z ε,
      HasDerivAt (fun v => F v t) (D u t) u := by
    filter_upwards [htmem] with t ht
    intro u hu
    have huU := hsub (Metric.ball_subset_closedBall hu)
    have hL' : HasDerivAt (fun v : ℂ => L v t) (t:ℂ) u := by
      simpa [L] using
        (((hasDerivAt_id u).sub_const w).const_mul (t:ℂ)).const_add w
    have hg' := (hg.differentiableAt (hU.mem_nhds
      (hm u huU t ⟨ht.1.le,ht.2⟩))).hasDerivAt
    have hcomp := hg'.comp u hL'
    have hprod : HasDerivAt (fun v : ℂ => F v t)
        (1*g (L u t)+(u-w)*(deriv g (L u t)*(t:ℂ))) u :=
      ((hasDerivAt_id u).sub_const w).mul hcomp
    have he : (1:ℂ)*g (L u t)+(u-w)*(deriv g (L u t)*(t:ℂ)) =
        D u t := by
      dsimp only [D]
      ring
    rw [he] at hprod
    exact hprod
  have hconst : Integrable (fun _ : ℝ => |M|) μ := integrable_const _
  obtain ⟨_,hP⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    hFm (hFint z hz) hDm hb hconst hdiff
  have hFTC (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => (s:ℂ)*g (L z s)) (D z t) t := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hcast : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt
    have hline : HasDerivAt (L z) (z-w) t := by
      simpa [L] using (hcast.mul_const (z-w)).const_add w
    have hg' := (hg.differentiableAt (hU.mem_nhds
      (hm z hz t ht'))).hasDerivAt
    have hcomp := hg'.scomp t hline
    convert hcast.mul hcomp using 1 <;>
      simp [D,Function.comp_def,smul_eq_mul] <;> ring
  have hval : (∫ t, D z t ∂μ) = g z := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hDi
    rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)] at he
    simpa [μ,L] using he
  rw [hval] at hP
  exact hP

/-- The fundamental theorem on the actual closed C¹ path annihilates
the regular part; no winding-number hypothesis is used here. -/
theorem walks_closed_regular_integral (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hclose : γ 0 = γ 1)
    (hpath : MapsTo γ (Set.Icc (0:ℝ) 1) U) :
    (∫ t in (0:ℝ)..1, g (γ t)*deriv γ t) = 0 := by
  obtain ⟨P,hP⟩ := walks_convex_primitive U hU hconv g hg (γ 0)
    (hpath (by norm_num))
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (P ∘ γ) (g (γ t)*deriv γ t) t := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have h := (hP (γ t) (hpath ht')).scomp t
      ((hγ.differentiable (by norm_num)) t).hasDerivAt
    simpa [smul_eq_mul,mul_comm] using h
  have hi : IntervalIntegrable (fun t => g (γ t)*deriv γ t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact (hg.continuousOn.comp hγ.continuous.continuousOn hpath).mul
      (hγ.continuous_deriv (by norm_num)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [Function.comp_def,hclose]

/-- Exact simple-pole Cauchy evaluation on the actual admissible
contour. The only hypotheses are the original ProfileConditions. -/
theorem walks_scalar_cauchy_one (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (θ : ℝ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ 1 =
      (canonicalF k (2*b 0 a*Real.cos θ):ℂ) := by
  rw [walks_scalar_cauchy_remainder b f γ hp a ha k hk θ]
  obtain ⟨hy,hy'⟩ := walks_symbol_band b f γ hp a θ ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hw : symbol (b 0 a) θ ∈ U := hband _ hy
  have hd := walks_cauchy_regular_part U hU (f k) (hf k hk) _ hw
  have hzero := walks_closed_regular_integral U hU hconv _ hd (γ a)
    hcd hclose (fun t ht => (hpath t ht).1)
  rw [hzero,mul_zero,add_zero]

/-- The first actual contour coefficient after exact scalar evaluation;
only the real Fourier-to-quarter-period normalization remains. -/
theorem walks_first_canonical_fourier (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) :
    contourG f γ (withoutTop b 1) a 1 =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        mode θ * (canonicalF 1 (2*b 0 a*Real.cos θ):ℂ) := by
  rw [walks_first_cauchy_exchange b f γ hp a ha]
  simp_rw [walks_scalar_cauchy_one b f γ hp a ha 1 (by omega)]

/-- The inverse tilt inherits the symmetry of the already certified
strictly monotone Eulerian tilt. -/
theorem walks_Ip_odd (y : ℝ) (hy : y ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    UL.Ip (-y) = -UL.Ip y := by
  have hn : -y ∈ Set.Ioo (-(1/2):ℝ) (1/2) := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  apply UL.Lp_strictMono.injective
  rw [UL.Lp_Ip hn,UL.Lp_odd,UL.Lp_Ip hy]

/-- The even second cumulant follows by differentiating the existing
odd first cumulant, using the certified cumulant derivative. -/
theorem walks_kappa_two_even (s : ℝ) : κ 2 (-s) = κ 2 s := by
  have hodd (u : ℝ) : κ 1 (-u) = -κ 1 u := by
    rw [κ_one_eq_Lp,UL.Lp_odd]
  have h := (hasDerivAt_κ 1 (-s)).comp s (hasDerivAt_id s).neg
  have he : (κ 1 ∘ fun u : ℝ => -u) = (fun u : ℝ => -κ 1 u) :=
    funext hodd
  rw [he] at h
  have hu := h.unique (hasDerivAt_κ 1 s).neg
  norm_num at hu
  linarith

theorem walks_kappa_three_odd (s : ℝ) : κ 3 (-s) = -κ 3 s := by
  have h := (hasDerivAt_κ 2 (-s)).comp s (hasDerivAt_id s).neg
  have he : (κ 2 ∘ fun u : ℝ => -u) = κ 2 :=
    funext walks_kappa_two_even
  rw [he] at h
  have hu := h.unique (hasDerivAt_κ 2 s)
  norm_num at hu
  linarith

/-- Parity of the actual first canonical correction, not an assumed
symmetry of the complex extension. -/
theorem walks_canonical_one_odd (y : ℝ)
    (hy : y ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    canonicalF 1 (-y) = -canonicalF 1 y := by
  rw [canonical_f_one,canonical_f_one,walks_Ip_odd y hy]
  unfold L1
  rw [walks_kappa_three_odd,walks_kappa_two_even]
  ring

/-- Exact Fourier real-part extraction on the original band. The
canonical coefficient is continuous along the symbol by the actual
analytic extension stipulated in ProfileConditions. -/
theorem walks_canonical_fourier_real (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) :
    (fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
      mode θ*(canonicalF k (2*b 0 a*Real.cos θ):ℂ)).re =
      (2*Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        canonicalF k (2*b 0 a*Real.cos θ)*Real.cos θ := by
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hs : Continuous (symbol (b 0 a)) := by unfold symbol; fun_prop
  have hc : Continuous (fun θ : ℝ => (canonicalF k (2*b 0 a*Real.cos θ):ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    have he : (fun v : ℝ => (canonicalF k (2*b 0 a*Real.cos v):ℂ)) =
        f k ∘ symbol (b 0 a) := by
      funext v
      exact (hp.2.2.1 k hk _ (walks_symbol_band b f γ hp a v ha).2).symm
    rw [he]
    have hmem : symbol (b 0 a) θ ∈ U :=
      hband _ (walks_symbol_band b f γ hp a θ ha).1
    have hfk : ContinuousAt (f k) (symbol (b 0 a) θ) :=
      (hf k hk).continuousOn.continuousAt (hU.mem_nhds hmem)
    exact hfk.comp (hs.continuousAt : ContinuousAt (symbol (b 0 a)) θ)
  have hm : Continuous mode := by unfold mode; fun_prop
  have hi : IntervalIntegrable (fun θ : ℝ =>
      mode θ*(canonicalF k (2*b 0 a*Real.cos θ):ℂ)) volume (-Real.pi) Real.pi :=
    (hm.mul hc).intervalIntegrable (-Real.pi) Real.pi
  have he := Complex.reCLM.intervalIntegral_comp_comm hi
  change (∫ θ in (-Real.pi)..Real.pi,
    (mode θ*(canonicalF k (2*b 0 a*Real.cos θ):ℂ)).re) =
      (∫ θ in (-Real.pi)..Real.pi,
        mode θ*(canonicalF k (2*b 0 a*Real.cos θ):ℂ)).re at he
  have hmode (θ : ℝ) : (mode θ).re = Real.cos θ := by
    unfold mode
    rw [Complex.exp_re]
    simp [Complex.mul_re,Complex.mul_im]
  unfold fourierNorm
  rw [← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,← he]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  simp [Complex.mul_re,hmode,mul_comm]

/-- Quarter-period reduction for a continuous real response on
the frozen band with the required oddness on that band. Only the
existing change-of-variable and interval-additivity lemmas are used. -/
theorem walks_quarter_period (x : ℝ) (hx : 0 ≤ x) (g : ℝ → ℝ)
    (hc : Continuous (fun θ : ℝ => g (2*x*Real.cos θ)))
    (ho : ∀ y ∈ Set.Icc (-2*x) (2*x), g (-y) = -g y) :
    (∫ θ in (-Real.pi)..Real.pi, g (2*x*Real.cos θ)*Real.cos θ) =
      4*(∫ θ in (0:ℝ)..(Real.pi/2), g (2*x*Real.sin θ)*Real.sin θ) := by
  let G : ℝ → ℝ := fun θ => g (2*x*Real.cos θ)*Real.cos θ
  have hG : Continuous G := hc.mul Real.continuous_cos
  have hneg (θ : ℝ) : G (-θ) = G θ := by simp [G,Real.cos_neg]
  have hreflect (θ : ℝ) : G (Real.pi-θ) = G θ := by
    have hb : 2*x*Real.cos θ ∈ Set.Icc (-2*x) (2*x) := by
      have h0 : 0 ≤ 2*x := by positivity
      have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) h0
      have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) h0
      exact ⟨by linarith,by linarith⟩
    unfold G
    rw [Real.cos_pi_sub]
    rw [show 2*x*(-Real.cos θ) = -(2*x*Real.cos θ) by ring, ho _ hb]
    ring
  have hn : (∫ θ in (-Real.pi)..0, G θ) = ∫ θ in (0:ℝ)..Real.pi, G θ := by
    have h := intervalIntegral.integral_comp_neg G (a:=(0:ℝ)) (b:=Real.pi)
    simpa only [hneg,neg_zero] using h.symm
  have hr : (∫ θ in (Real.pi/2)..Real.pi, G θ) =
      ∫ θ in (0:ℝ)..(Real.pi/2), G θ := by
    have h := intervalIntegral.integral_comp_sub_left G
      (a:=(0:ℝ)) (b:=Real.pi/2) Real.pi
    have hh : Real.pi-Real.pi/2 = Real.pi/2 := by ring
    simpa only [hreflect,hh,sub_zero] using h.symm
  have hq : (∫ θ in (0:ℝ)..(Real.pi/2), G θ) =
      ∫ θ in (0:ℝ)..(Real.pi/2), g (2*x*Real.sin θ)*Real.sin θ := by
    have h := intervalIntegral.integral_comp_sub_left G
      (a:=(0:ℝ)) (b:=Real.pi/2) (Real.pi/2)
    simpa only [G,Real.cos_pi_div_two_sub,sub_self,sub_zero] using h.symm
  change (∫ θ in (-Real.pi)..Real.pi, G θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (-Real.pi) 0) (hG.intervalIntegrable 0 Real.pi),
    hn,← intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable 0 (Real.pi/2)) (hG.intervalIntegrable (Real.pi/2) Real.pi),
    hr,hq]
  ring

/-- First literal transport target, including the actual quarter-period
normalization of the manuscript. -/
theorem walks_first_identification (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    b 0 a * actualG f γ (withoutTop b 1) a 1 = phi 1 (2*b 0 a) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hs : Continuous (symbol (b 0 a)) := by unfold symbol; fun_prop
  have hc : Continuous (fun θ : ℝ => canonicalF 1 (2*b 0 a*Real.cos θ)) := by
    have he : (fun θ : ℝ => canonicalF 1 (2*b 0 a*Real.cos θ)) =
        (fun θ : ℝ => (f 1 (symbol (b 0 a) θ)).re) := by
      funext θ
      rw [show f 1 (symbol (b 0 a) θ) =
        (canonicalF 1 (2*b 0 a*Real.cos θ):ℂ) from
          hp.2.2.1 1 (by omega) _ (walks_symbol_band b f γ hp a θ ha).2]
      simp
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hmem : symbol (b 0 a) θ ∈ U :=
      hband _ (walks_symbol_band b f γ hp a θ ha).1
    have hf1 : ContinuousAt (f 1) (symbol (b 0 a) θ) :=
      (hf 1 (by omega)).continuousOn.continuousAt (hU.mem_nhds hmem)
    have hfs : ContinuousAt (f 1 ∘ symbol (b 0 a)) θ :=
      hf1.comp (hs.continuousAt : ContinuousAt (symbol (b 0 a)) θ)
    exact Complex.continuous_re.continuousAt.comp hfs
  have ho : ∀ y ∈ Set.Icc (-2*b 0 a) (2*b 0 a),
      canonicalF 1 (-y) = -canonicalF 1 y := by
    intro y hy
    exact walks_canonical_one_odd y ⟨by linarith [hy.1],by linarith [hy.2]⟩
  unfold actualG
  rw [walks_first_canonical_fourier b f γ hp a ha,
    walks_canonical_fourier_real b f γ hp a ha 1 (by omega),
    walks_quarter_period (b 0 a) hb.le (canonicalF 1) hc ho]
  unfold phi
  have he : (∫ u in (0:ℝ)..(Real.pi/2),
      2*b 0 a*Real.sin u*canonicalF 1 (2*b 0 a*Real.sin u)) =
      2*b 0 a * ∫ u in (0:ℝ)..(Real.pi/2),
        canonicalF 1 (2*b 0 a*Real.sin u)*Real.sin u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    ring
  rw [he]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- Exact expansion of the second recursive resolvent jet. The two
insertions retain the literal infinite-lattice kernels. -/
theorem walks_second_jet_expansion (b : Profiles) (a : ℝ) (z : ℂ)
    (i j : ℤ) :
    resolventJet b a z 2 i j =
      resolventStep b a z 1 (resolventJet b a z 1) i j +
      resolventStep b a z 2 (frozenKernel (b 0 a) z) i j := by
  rw [resolventJet]
  let g : Fin 2 → ℂ := fun k =>
    resolventStep b a z (k.val+1)
      (resolventJet b a z (1-k.val)) i j
  change (∑ k : Fin 2, g k) = _
  rw [Fin.sum_univ_two]
  change resolventStep b a z 1 (resolventJet b a z 1) i j +
      resolventStep b a z 2 (resolventJet b a z 0) i j = _
  rw [resolvent_zero]

/-- The frozen simple-pole contribution for every actual canonical
coefficient, including f_2. This reuses the certified scalar Cauchy
formula and the actual compact-contour Fubini bound. -/
theorem walks_frozen_canonical (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) :
    contourApply (f k) (γ a) (fun z => frozenKernel (b 0 a) z 0 (-1)) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        mode θ*(canonicalF k (2*b 0 a*Real.cos θ):ℂ) := by
  have he : (fun z => frozenKernel (b 0 a) z 0 (-1)) =
      multiplierEntry (b 0 a) 1 mode := by
    funext z
    exact frozen_entry_multiplier (b 0 a) z
  rw [he]
  apply literal_cauchy_evaluation
  · exact walks_cauchy_product_integrable b f γ hp a ha k hk 1 mode
      (by unfold mode; fun_prop)
  · intro θ hθ
    exact walks_scalar_cauchy_one b f γ hp a ha k hk θ

/-- Exact reduction of the full first contour coefficient. The affine
first jet is the only extra term beyond the already evaluated frozen
canonical contribution. -/
theorem walks_full_first_contour (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    contourG f γ b a 1 =
      contourApply (f 0) (γ a) (fun z => resolventJet b a z 1 0 (-1)) +
      contourApply (f 1) (γ a) (fun z => frozenKernel (b 0 a) z 0 (-1)) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hdom : MapsTo (γ a) (Set.Icc (0:ℝ) 1) (frozenDomain (b 0 a)) := by
    intro t ht hz
    obtain ⟨y,hy,he⟩ := hz
    exact (hpath t ht).2 y hy he.symm
  have hJ (q : ℕ) : ContinuousOn
      (fun t => resolventJet b a (γ a t) q 0 (-1)) (Set.Icc (0:ℝ) 1) :=
    (actual_resolvent_jet_holomorphic b a hb.le (by linarith) q 0 (-1)).continuousOn.comp
      hcont hdom
  have hF (k : ℕ) (hk : k < 3) : ContinuousOn
      (fun t => f k (γ a t)) (Set.Icc (0:ℝ) 1) :=
    (hf k hk).continuousOn.comp hcont (fun t ht => (hpath t ht).1)
  have hd : ContinuousOn (deriv (γ a)) (Set.Icc (0:ℝ) 1) :=
    (hcd.continuous_deriv (by norm_num)).continuousOn
  have hi0 : IntervalIntegrable (fun t => f 0 (γ a t)*
      resolventJet b a (γ a t) 1 0 (-1)*deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact ((hF 0 (by omega)).mul (hJ 1)).mul hd
  have hi1 : IntervalIntegrable (fun t => f 1 (γ a t)*
      frozenKernel (b 0 a) (γ a t) 0 (-1)*deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    have hK := hJ 0
    simp only [resolvent_zero] at hK
    exact ((hF 1 (by omega)).mul hK).mul hd
  unfold contourG contourApply contourNorm
  rw [← mul_add, ← intervalIntegral.integral_add hi0 hi1]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change (∑ k ∈ Finset.range (1+1), f k (γ a t)*
      resolventJet b a (γ a t) (1-k) 0 (-1))*deriv (γ a) t =
    f 0 (γ a t)*resolventJet b a (γ a t) 1 0 (-1)*deriv (γ a) t +
      f 1 (γ a t)*frozenKernel (b 0 a) (γ a t) 0 (-1)*deriv (γ a) t
  norm_num [Finset.sum_range_succ, resolvent_zero] <;> ring

/-- Split the literal top-removed second contour into its three
analytic contributions. All three are interval integrable on the
original contour by the certified holomorphy of the actual jets.
In particular, the first jet is the full first jet by prefix
invariance, not an additional approximation. -/
theorem walks_second_contour_reduction (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    contourG f γ (withoutTop b 2) a 2 =
      contourApply (f 0) (γ a)
        (fun z => resolventJet (withoutTop b 2) a z 2 0 (-1)) +
      contourApply (f 1) (γ a) (fun z => resolventJet b a z 1 0 (-1)) +
      contourApply (f 2) (γ a) (fun z => frozenKernel (b 0 a) z 0 (-1)) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hbase : withoutTop b 2 0 a = b 0 a := by simp [withoutTop]
  have hdom : MapsTo (γ a) (Set.Icc (0:ℝ) 1) (frozenDomain (b 0 a)) := by
    intro t ht hz
    obtain ⟨y,hy,he⟩ := hz
    exact (hpath t ht).2 y hy he.symm
  have hJ (q : ℕ) : ContinuousOn
      (fun t => resolventJet (withoutTop b 2) a (γ a t) q 0 (-1))
        (Set.Icc (0:ℝ) 1) := by
    apply (actual_resolvent_jet_holomorphic (withoutTop b 2) a
      (by rw [hbase]; exact hb.le) (by rw [hbase]; linarith) q 0 (-1)).continuousOn.comp hcont
    simpa only [hbase] using hdom
  have hF (k : ℕ) (hk : k < 3) : ContinuousOn
      (fun t => f k (γ a t)) (Set.Icc (0:ℝ) 1) :=
    (hf k hk).continuousOn.comp hcont (fun t ht => (hpath t ht).1)
  have hd : ContinuousOn (deriv (γ a)) (Set.Icc (0:ℝ) 1) :=
    (hcd.continuous_deriv (by norm_num)).continuousOn
  have hi0 : IntervalIntegrable (fun t => f 0 (γ a t)*
      resolventJet (withoutTop b 2) a (γ a t) 2 0 (-1)*deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact ((hF 0 (by omega)).mul (hJ 2)).mul hd
  have hi1 : IntervalIntegrable (fun t => f 1 (γ a t)*
      resolventJet b a (γ a t) 1 0 (-1)*deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    have h := hJ 1
    simp_rw [walks_second_prefix_first b a] at h
    exact ((hF 1 (by omega)).mul h).mul hd
  have hi2 : IntervalIntegrable (fun t => f 2 (γ a t)*
      frozenKernel (b 0 a) (γ a t) 0 (-1)*deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    have h := hJ 0
    simp only [resolvent_zero,hbase] at h
    exact ((hF 2 (by omega)).mul h).mul hd
  unfold contourG contourApply contourNorm
  rw [← mul_add, ← mul_add]
  congr 1
  let F0 : ℝ → ℂ := fun t => f 0 (γ a t)*
    resolventJet (withoutTop b 2) a (γ a t) 2 0 (-1)*deriv (γ a) t
  let F1 : ℝ → ℂ := fun t => f 1 (γ a t)*
    resolventJet b a (γ a t) 1 0 (-1)*deriv (γ a) t
  let F2 : ℝ → ℂ := fun t => f 2 (γ a t)*
    frozenKernel (b 0 a) (γ a t) 0 (-1)*deriv (γ a) t
  change _ = ((∫ t in (0:ℝ)..1, F0 t) + ∫ t in (0:ℝ)..1, F1 t) +
    ∫ t in (0:ℝ)..1, F2 t
  have h01 : (∫ t in (0:ℝ)..1, F0 t + F1 t) =
      (∫ t in (0:ℝ)..1, F0 t) + ∫ t in (0:ℝ)..1, F1 t :=
    intervalIntegral.integral_add hi0 hi1
  have h012 : (∫ t in (0:ℝ)..1, (F0 t + F1 t) + F2 t) =
      (∫ t in (0:ℝ)..1, F0 t + F1 t) + ∫ t in (0:ℝ)..1, F2 t :=
    intervalIntegral.integral_add (hi0.add hi1) hi2
  rw [← h01, ← h012]
  apply intervalIntegral.integral_congr
  intro t ht
  change (∑ k ∈ Finset.range (2+1), f k (γ a t)*
      resolventJet (withoutTop b 2) a (γ a t) (2-k) 0 (-1))*deriv (γ a) t =
    f 0 (γ a t)*resolventJet (withoutTop b 2) a (γ a t) 2 0 (-1)*deriv (γ a) t +
      f 1 (γ a t)*resolventJet b a (γ a t) 1 0 (-1)*deriv (γ a) t +
      f 2 (γ a t)*frozenKernel (b 0 a) (γ a t) 0 (-1)*deriv (γ a) t
  norm_num [Finset.sum_range_succ,resolvent_zero,hbase,
    walks_second_prefix_first b a] <;> ring

/-- The actual second spatial insertion, with the quadratic bond
coordinate on each of the two nearest-neighbor edges. -/
def walksSquareTerm (x : ℝ) (z : ℂ) (e m : ℤ) : ℂ :=
  frozenKernel x z 0 m * ((((m+e:ℤ):ℝ):ℂ)^2 *
    frozenKernel x z (m+2*e-1) (-1))

/-- Absolute summability at quadratic weight on the actual exterior,
using the same certified exponential envelope as at first order. -/
theorem walks_square_summable (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (e : ℤ) (he : |(e:ℝ)| ≤ 1) :
    Summable (walksSquareTerm x z e) := by
  obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ := frozen_local_decay x hx hx2 z hz
  have hU' (i j : ℤ) : ‖frozenKernel x z i j‖ ≤ A := by
    have hh : Real.exp (-c*d i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (d_nonneg i j)])
    exact (hK z hzU i j).trans (by simpa using mul_le_mul_of_nonneg_left hh hA)
  have hs : Summable (fun m : ℤ => (A^2*C c 2)*((1+d 0 m)^2)⁻¹) :=
    (shifted_envelope_summable 0).mul_left _
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro m
  have hm : |((m+e:ℤ):ℝ)| ≤ 1+|(m:ℝ)| := by
    rw [Int.cast_add]
    have hh := abs_add_le (m:ℝ) (e:ℝ)
    linarith
  have hm2 : |((m+e:ℤ):ℝ)|^2 ≤ (1+|(m:ℝ)|)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hk : ‖frozenKernel x z 0 m‖ ≤ A*Real.exp (-c*|(m:ℝ)|) := by
    simpa only [d,Int.cast_zero,zero_sub,abs_neg] using hK z hzU 0 m
  unfold walksSquareTerm
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (A*Real.exp (-c*|(m:ℝ)|)) * ((1+|(m:ℝ)|)^2*A) := by
      apply mul_le_mul hk _ (by positivity) (by positivity)
      exact mul_le_mul hm2 (hU' (m+2*e-1) (-1)) (norm_nonneg _) (by positivity)
    _ = A^2*((1+|(m:ℝ)|)^2*Real.exp (-c*|(m:ℝ)|)) := by ring
    _ ≤ A^2*(C c 2*((1+|(m:ℝ)|)^2)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      exact weighted_exp_bound c _ hc (abs_nonneg (m:ℝ)) 2
    _ = _ := by simp only [d,Int.cast_zero,zero_sub,abs_neg]; ring

/-- Exact single L_2 insertion after the top coefficient is removed:
the term proportional to b_1' vanishes by the already certified
lattice reflection, leaving precisely the quadratic spatial term. -/
theorem walks_second_single_insertion (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) :
    resolventStep (withoutTop b 2) a z 2 (frozenKernel (b 0 a) z) 0 (-1) =
      ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ) *
        ((∑' m : ℤ, walksSquareTerm (b 0 a) z 0 m) +
         (∑' m : ℤ, walksSquareTerm (b 0 a) z 1 m)) := by
  let x := b 0 a
  let p := deriv (b 1) a
  let v := iteratedDeriv 2 (b 0) a/2
  have hF := walks_spatial_summable x h0 h1 z hz 0 (by norm_num)
  have hG := walks_spatial_summable x h0 h1 z hz 1 (by norm_num)
  have hQ := walks_square_summable x h0 h1 z hz 0 (by norm_num)
  have hS := walks_square_summable x h0 h1 z hz 1 (by norm_num)
  have hj (m : ℤ) : bondJet (withoutTop b 2) a 2 m =
      (m:ℝ)*p+(m:ℝ)^2*v := by
    rw [UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_two]
    simp [withoutTop,p,v] <;> ring
  calc
    _ = ∑' m : ℤ, ((p:ℂ)*(walksSpatialTerm x z 0 m + walksSpatialTerm x z 1 m) +
        (v:ℂ)*(walksSquareTerm x z 0 m + walksSquareTerm x z 1 m)) := by
      unfold resolventStep
      apply tsum_congr
      intro m
      rw [hj m,hj (m+1)]
      simp [walksSpatialTerm,walksSquareTerm,withoutTop,x] <;> push_cast <;> ring
    _ = (p:ℂ)*((∑' m : ℤ, walksSpatialTerm x z 0 m) +
          (∑' m : ℤ, walksSpatialTerm x z 1 m)) +
        (v:ℂ)*((∑' m : ℤ, walksSquareTerm x z 0 m) +
          (∑' m : ℤ, walksSquareTerm x z 1 m)) := by
      rw [((hF.add hG).mul_left (p:ℂ)).tsum_add ((hQ.add hS).mul_left (v:ℂ)),
        tsum_mul_left,tsum_mul_left,hF.tsum_add hG,hQ.tsum_add hS]
    _ = _ := by rw [walks_spatial_tsum_zero,walks_spatial_tsum_zero]; simp [v,x]

/-- Exact second-jet reduction: only the genuine double insertion
and the quadratic single insertion remain. -/
theorem walks_second_jet_spatial_reduction (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) :
    resolventJet (withoutTop b 2) a z 2 0 (-1) =
      resolventStep (withoutTop b 2) a z 1
        (resolventJet (withoutTop b 2) a z 1) 0 (-1) +
      ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ) *
        ((∑' m : ℤ, walksSquareTerm (b 0 a) z 0 m) +
         (∑' m : ℤ, walksSquareTerm (b 0 a) z 1 m)) := by
  rw [walks_second_jet_expansion]
  have he : withoutTop b 2 0 a = b 0 a := by simp [withoutTop]
  rw [he,walks_second_single_insertion b a h0 h1 z hz]

/-- The double pole with constant numerator has an explicit
single-valued primitive along the actual closed path. -/
theorem walks_closed_pole_two (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (w : ℂ) (hclose : γ 0 = γ 1)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ≠ w) :
    (∫ t in (0:ℝ)..1, ((γ t-w)^2)⁻¹*deriv γ t) = 0 := by
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun u : ℝ => -(γ u-w)⁻¹)
        (((γ t-w)^2)⁻¹*deriv γ t) t := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hsub : HasDerivAt (fun u : ℝ => γ u-w) (deriv γ t) t :=
      ((hγ.differentiable (by norm_num)) t).hasDerivAt.sub_const w
    have hInv : HasDerivAt (fun u : ℂ => u⁻¹)
        (-((γ t-w)^2)⁻¹) (γ t-w) :=
      hasDerivAt_inv (sub_ne_zero.mpr (hn t ht'))
    have h := (hInv.scomp t hsub).neg
    simpa only [Function.comp_def,smul_eq_mul,mul_neg,neg_neg,mul_comm] using h
  have hi : IntervalIntegrable (fun t => ((γ t-w)^2)⁻¹*deriv γ t)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact (((hγ.continuous.continuousOn.sub continuousOn_const).pow 2).inv₀
      (fun t ht => pow_ne_zero _ (sub_ne_zero.mpr (hn t ht)))).mul
      (hγ.continuous_deriv (by norm_num)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [hclose]

/-- Exact order-two scalar Cauchy evaluation. Two applications of
the certified removable-singularity construction isolate the
derivative, while the constant double pole and the regular part
have zero integral. -/
theorem walks_scalar_cauchy_two (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (θ : ℝ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ 2 =
      deriv (f k) (symbol (b 0 a) θ) := by
  obtain ⟨hy,hy'⟩ := walks_symbol_band b f γ hp a θ ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  let y : ℝ := 2*b 0 a*Real.cos θ
  let w : ℂ := (y:ℂ)
  let g : ℂ → ℂ := dslope (f k) w
  let r : ℂ → ℂ := dslope g w
  have hw : w ∈ U := hband y hy
  have hg : DifferentiableOn ℂ g U :=
    walks_cauchy_regular_part U hU (f k) (hf k hk) w hw
  have hr : DifferentiableOn ℂ r U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hw)).mpr hg
  have hmap : MapsTo (γ a) (Set.Icc (0:ℝ) 1) U :=
    fun t ht => (hpath t ht).1
  have hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ a t ≠ w :=
    fun t ht => (hpath t ht).2 y hy
  have hd : ContinuousOn (deriv (γ a)) (Set.Icc (0:ℝ) 1) :=
    (hcd.continuous_deriv (by norm_num)).continuousOn
  have hidx := hindex y hy
  have hzero := walks_closed_pole_two (γ a) hcd w hclose hn
  have hregzero := walks_closed_regular_integral U hU hconv r hr
    (γ a) hcd hclose hmap
  have hi0 : IntervalIntegrable (fun t => f k w *
      (((γ a t-w)^2)⁻¹*deriv (γ a) t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact continuousOn_const.mul
      ((((hcont.sub continuousOn_const).pow 2).inv₀
        (fun t ht => pow_ne_zero _ (sub_ne_zero.mpr (hn t ht)))).mul hd)
  have hi1 : IntervalIntegrable (fun t => g w *
      ((γ a t-w)⁻¹*deriv (γ a) t)) volume 0 1 :=
    hidx.1.const_mul _
  have hi2 : IntervalIntegrable (fun t => r (γ a t)*deriv (γ a) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact (hr.continuousOn.comp hcont hmap).mul hd
  have he : (∫ t in (0:ℝ)..1, (f k (γ a t)/(γ a t-w)^2)*deriv (γ a) t) =
      ∫ t in (0:ℝ)..1,
        (f k w*(((γ a t-w)^2)⁻¹*deriv (γ a) t) +
          g w*((γ a t-w)⁻¹*deriv (γ a) t)) +
        r (γ a t)*deriv (γ a) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hne := hn t ht'
    change (f k (γ a t)/(γ a t-w)^2)*deriv (γ a) t =
      (f k w*(((γ a t-w)^2)⁻¹*deriv (γ a) t) +
        g w*((γ a t-w)⁻¹*deriv (γ a) t)) + r (γ a t)*deriv (γ a) t
    dsimp only [r]
    rw [dslope_of_ne g hne]
    dsimp only [g]
    simp only [slope,vsub_eq_sub,smul_eq_mul,dslope_of_ne (f k) hne]
    field_simp [sub_ne_zero.mpr hne]
    <;> ring
  unfold scalarCauchy
  change contourNorm * (∫ t in (0:ℝ)..1,
    (f k (γ a t)/(γ a t-w)^2)*deriv (γ a) t) = deriv (f k) w
  rw [he, intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    hzero,hregzero,mul_zero,zero_add,add_zero]
  have hnorm : contourNorm * (∫ t in (0:ℝ)..1,
    (γ a t-w)⁻¹*deriv (γ a) t) = 1 := hidx.2
  rw [mul_left_comm contourNorm (g w),hnorm,mul_one]
  exact dslope_same (f k) w

/-- Three literal frozen kernels along two consecutive insertions,
indexed by the right endpoints of the crossed bonds. The indices
e and h distinguish the two orientations of each edge. -/
def walksDoubleKernel (x : ℝ) (z : ℂ) (e h : ℤ) (v : ℤ × ℤ) : ℂ :=
  frozenKernel x z 0 (v.1-e) *
    frozenKernel x z (v.1+e-1) (v.2-h) *
    frozenKernel x z (v.2+h-1) (-1)

/-- Reversal followed by reflection about the midpoint of the open
entry interchanges the two bond orientations and negates their
coordinates. This is an exact identity of the literal Fourier kernel. -/
theorem walks_double_reflection (x : ℝ) (z : ℂ) (e h : ℤ) (m n : ℤ) :
    walksDoubleKernel x z h e (-n,-m) =
      walksDoubleKernel x z e h (m,n) := by
  unfold walksDoubleKernel
  dsimp only
  rw [walks_frozen_difference x z 0 (-n-h) (n+h-1) (-1) (by omega),
    walks_frozen_difference x z (-n+h-1) (-m-e) (m+e-1) (n-h) (by omega),
    walks_frozen_difference x z (-m+e-1) (-1) 0 (m-e) (by omega)]
  ring

/-- Product summability for the two independent endpoint envelopes.
The intermediate resolvent factor is bounded by its uniform local
norm. This is a joint absolute bound, not just iterated convergence. -/
theorem walks_double_weight_summable (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (e h : ℤ)
    (w : ℤ × ℤ → ℂ)
    (hw : ∀ v, ‖w v‖ ≤
      2*(1+d 0 (v.1-e))*(1+d (v.2+h-1) (-1))) :
    Summable (fun v : ℤ × ℤ => walksDoubleKernel x z e h v*w v) := by
  obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ := frozen_local_decay x hx hx2 z hz
  have hC : 0 ≤ C c 1 := by unfold C; positivity
  have hbound (i j : ℤ) : ‖frozenKernel x z i j‖ ≤ A := by
    have he : Real.exp (-c*d i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (d_nonneg i j)])
    exact (hK z hzU i j).trans (by simpa using mul_le_mul_of_nonneg_left he hA)
  let F : ℤ → ℝ := fun m => ((1+d 0 (m-e))^2)⁻¹
  let G : ℤ → ℝ := fun n => ((1+d (n+h-1) (-1))^2)⁻¹
  have hF : Summable F := by
    have he := (Equiv.subRight e).summable_iff.mpr (shifted_envelope_summable 0)
    exact he
  have hG : Summable G := by
    have he : G = fun n : ℤ => ((1+d (-h) n)^2)⁻¹ := by
      funext n
      dsimp only [G]
      have hh : d (n+h-1) (-1) = d (-h) n := by
        unfold d
        push_cast
        rw [show (n:ℝ)+(h:ℝ)-1-(-1) = -(-(h:ℝ)-(n:ℝ)) by ring,abs_neg]
      rw [hh]
    rw [he]
    exact shifted_envelope_summable (-h)
  have hFG : Summable (fun v : ℤ × ℤ => F v.1*G v.2) := by
    apply (summable_prod_of_nonneg (fun v => by dsimp [F,G]; positivity)).mpr
    refine ⟨fun m => hG.mul_left (F m), ?_⟩
    simp_rw [tsum_mul_left]
    exact hF.mul_right (∑' n, G n)
  let D : ℝ := 2*A^3*(C c 1)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (hFG.mul_left D)
  intro v
  have hm := hK z hzU 0 (v.1-e)
  have hn := hK z hzU (v.2+h-1) (-1)
  have hj := hbound (v.1+e-1) (v.2-h)
  unfold walksDoubleKernel
  simp only [norm_mul]
  calc
    _ ≤ (A*Real.exp (-c*d 0 (v.1-e)) * A *
          (A*Real.exp (-c*d (v.2+h-1) (-1)))) *
        (2*(1+d 0 (v.1-e))*(1+d (v.2+h-1) (-1))) := by
      apply mul_le_mul _ (hw v) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul hm hj (norm_nonneg _) (by positivity))
        hn (norm_nonneg _) (by positivity)
    _ = 2*A^3 *
        (((1+d 0 (v.1-e))*Real.exp (-c*d 0 (v.1-e))) *
         ((1+d (v.2+h-1) (-1))*Real.exp (-c*d (v.2+h-1) (-1)))) := by ring
    _ ≤ 2*A^3*((C c 1*F v.1)*(C c 1*G v.2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ _ (by
        have hd := d_nonneg (v.2+h-1) (-1)
        exact mul_nonneg (by linarith) (Real.exp_nonneg _)) (by
        exact mul_nonneg hC (by dsimp [F]; positivity))
      · simpa only [F,pow_one] using
          weighted_exp_bound c _ hc (d_nonneg 0 (v.1-e)) 1
      · simpa only [G,pow_one] using
          weighted_exp_bound c _ hc (d_nonneg (v.2+h-1) (-1)) 1
    _ = D*(F v.1*G v.2) := by dsimp only [D]; ring

/-- The mixed term of the two affine first-order bond insertions. -/
def walksDoubleMixed (x : ℝ) (z : ℂ) (e h : ℤ) (v : ℤ × ℤ) : ℂ :=
  walksDoubleKernel x z e h v * (((v.1+v.2:ℤ):ℝ):ℂ)

theorem walks_double_mixed_summable (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (e h : ℤ)
    (he : |(e:ℝ)| ≤ 1) (hh : |(h:ℝ)| ≤ 1) :
    Summable (walksDoubleMixed x z e h) := by
  apply walks_double_weight_summable x hx hx2 z hz e h
  intro v
  have hm : |(v.1:ℝ)| ≤ 1+d 0 (v.1-e) := by
    unfold d
    push_cast
    rw [zero_sub,abs_neg]
    have ha := abs_add_le ((v.1:ℝ)-(e:ℝ)) (e:ℝ)
    rw [sub_add_cancel] at ha
    linarith
  have hn : |(v.2:ℝ)| ≤ 1+d (v.2+h-1) (-1) := by
    unfold d
    push_cast
    rw [show (v.2:ℝ)+(h:ℝ)-1-(-1)=(v.2:ℝ)+(h:ℝ) by ring]
    have ha := abs_add_le ((v.2:ℝ)+(h:ℝ)) (-(h:ℝ))
    rw [add_neg_cancel_right,abs_neg] at ha
    linarith
  simp only [Complex.norm_real,Real.norm_eq_abs,Int.cast_add]
  have hab := abs_add_le (v.1:ℝ) (v.2:ℝ)
  have hd1 := d_nonneg 0 (v.1-e)
  have hd2 := d_nonneg (v.2+h-1) (-1)
  nlinarith [mul_nonneg hd1 hd2]

/-- The mixed summand changes sign under the same reflection. -/
theorem walks_double_mixed_reflection (x : ℝ) (z : ℂ)
    (e h m n : ℤ) :
    walksDoubleMixed x z h e (-n,-m) =
      -walksDoubleMixed x z e h (m,n) := by
  unfold walksDoubleMixed
  rw [walks_double_reflection]
  dsimp only
  push_cast
  ring

/-- The two reflected orientation classes cancel exactly in the
joint lattice sum. In particular, no mixed b_1 b_0' term survives
when the four orientations are added. -/
theorem walks_double_mixed_pair_zero (x : ℝ) (z : ℂ) (e h : ℤ) :
    (∑' v : ℤ × ℤ, walksDoubleMixed x z e h v) +
      (∑' v : ℤ × ℤ, walksDoubleMixed x z h e v) = 0 := by
  let R : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun v => (-v.2,-v.1),fun v => (-v.2,-v.1),
      by intro v; simp,by intro v; simp⟩
  have he := R.tsum_eq (walksDoubleMixed x z h e)
  change (∑' v : ℤ × ℤ, walksDoubleMixed x z h e (-v.2,-v.1)) =
    ∑' v : ℤ × ℤ, walksDoubleMixed x z h e v at he
  have hh (v : ℤ × ℤ) :
      walksDoubleMixed x z h e (-v.2,-v.1) =
        -walksDoubleMixed x z e h v := by
    rcases v with ⟨m,n⟩
    exact walks_double_mixed_reflection x z e h m n
  simp_rw [hh] at he
  rw [tsum_neg] at he
  rw [← he,add_neg_cancel]

/-- The ordinary derivative of a monomial with its literal
Fourier moment as a constant coefficient. -/
theorem walks_deriv_monomial (n : ℕ) (c : ℝ) :
    deriv (fun x : ℝ => c*x^n) =
      fun x => c*(n:ℝ)*x^(n-1) := by
  funext x
  have h := (((hasDerivAt_id x).fun_pow n).const_mul c).deriv
  simpa only [id_eq, mul_one, mul_assoc] using h

/-- The Euler derivative acts diagonally on the actual monomial
response; the multiplier is the walk length, not a formal symbol. -/
theorem walks_euler_monomial (n : ℕ) (c : ℝ) :
    eulerDerivative (fun x : ℝ => c*x^n) =
      fun x => ((n:ℝ)*c)*x^n := by
  funext x
  unfold eulerDerivative
  rw [walks_deriv_monomial]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    ring

/-- The Fourier response of the monomial of degree n. Its
coefficient is the exact frozen angular moment (no discretization). -/
def walksMonomialResponse (n : ℕ) (x : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    (2*x*Real.cos θ)^n*Real.cos θ

theorem walks_monomial_response_scale (n : ℕ) :
    walksMonomialResponse n =
      fun x => walksMonomialResponse n 1*x^n := by
  funext x
  unfold walksMonomialResponse
  have he : (∫ θ in (-Real.pi)..Real.pi,
      (2*x*Real.cos θ)^n*Real.cos θ) =
      x^n*(∫ θ in (-Real.pi)..Real.pi,
        (2*(1:ℝ)*Real.cos θ)^n*Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    change (2*x*Real.cos θ)^n*Real.cos θ =
      x^n*((2*(1:ℝ)*Real.cos θ)^n*Real.cos θ)
    rw [show 2*x*Real.cos θ=x*(2*1*Real.cos θ) by ring,mul_pow]
    ring
  rw [he]
  ring

/-- The two spatial polynomials in the manuscript are exactly the
second and mixed two-insertion moment weights. This identity acts
on the literal Fourier response of each monomial. -/
theorem walks_monomial_spatial_differential (n : ℕ) (x p q : ℝ) :
    let A := walksMonomialResponse n
    let E := eulerDerivative
    q/12*(E (E A) x-A x) +
      p^2/(24*x)*(E (E (E A)) x-E (E A) x-E A x+A x) =
      (q/12*((n:ℝ)^2-1)+
        p^2/(24*x)*((n:ℝ)-1)*((n:ℝ)^2-1))*A x := by
  dsimp only
  rw [walks_monomial_response_scale n]
  simp only [walks_euler_monomial]
  ring

/-- The mass-weighted second derivative supplies the constant-bond
two-insertion weight n(n+1). -/
theorem walks_monomial_mass_second (n : ℕ) (hn : 0 < n) (x : ℝ) :
    x*iteratedDeriv 2 (fun u : ℝ => u*u^n) x =
      (n:ℝ)*((n:ℝ)+1)*x^n := by
  have hf : (fun u : ℝ => u*u^n) = fun u => (1:ℝ)*u^(n+1) := by
    funext u
    rw [pow_succ]
    ring
  rw [hf, show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,
    walks_deriv_monomial]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_mul]
  rw [walks_deriv_monomial]
  have hp := pow_succ x (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hp
  rw [hp]
  ring

/-- The actual normalized open-walk Freud numerator equals the
differential expression at each monomial, including the external
first-order bond. The analytic extension from these polynomial
tests to the actual holomorphic weight is a separate obligation. -/
theorem walks_freud_monomial_differential {n : ℕ}
    [Nonempty (UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1)]
    (hn : 1 < n) (b : Profiles) (a : ℝ) (hb : b 0 a ≠ 0) :
    b 0 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          (withoutTop b 2) a (-1) 2 w).coeff 2) +
    b 1 a * UniformLanczos.Theorem516ActualWalkAverages20261206.average
      (fun w : UniformLanczos.Theorem516ActualWalkAverages20261206.Walk n 1 =>
        (UniformLanczos.Theorem516WalkCoefficientTransfer20261208.truncatedWalk
          b a (-1) 1 w).coeff 1) =
    let x := b 0 a
    let A : ℝ → ℝ := fun u => u^n
    let E := eulerDerivative
    (b 1 a)^2/2*iteratedDeriv 2 (fun u => u*A u) x +
      iteratedDeriv 2 (b 0) a/12*(E (E A) x-A x) +
      (deriv (b 0) a)^2/(24*x)*
        (E (E (E A)) x-E (E A) x-E A x+A x) := by
  rw [freud_open_second_withoutTop hn b a hb]
  dsimp only
  have hA : (fun u : ℝ => u^n) = (fun u : ℝ => (1:ℝ)*u^n) := by
    funext u; simp
  have hmass := walks_monomial_mass_second n (by omega) (b 0 a)
  have hm : iteratedDeriv 2 (fun u : ℝ => u*u^n) (b 0 a) =
      (n:ℝ)*((n:ℝ)+1)*(b 0 a)^n/(b 0 a) :=
    (eq_div_iff hb).2 (by simpa only [mul_comm] using hmass)
  rw [hm]
  simp only [hA,walks_euler_monomial, mul_one,one_mul]
  ring

section CanonicalReflection
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualExponentialParity20261202
open EulerianBridge.Saddle.ActualLogDerivativeJet20261203
open EulerianBridge.Saddle.ActualUniformLogDerivative20261203

/-- Reflection of every cumulant of positive order, by the already
certified cumulant derivative and the odd inverse tilt. -/
theorem walks_cumulant_reflection (n : ℕ) (hn : 0 < n) (s : ℝ) :
    κ n (-s) = (-1:ℝ)^n*κ n s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases h0 : n = 0
      · subst n
        rw [κ_one_eq_Lp,UL.Lp_odd]
        simp
      · have hpos : 0 < n := by omega
        have he : (κ n ∘ fun u : ℝ => -u) =
            fun u : ℝ => (-1:ℝ)^n*κ n u :=
          funext (fun u => ih n (by omega) hpos u)
        have h := (hasDerivAt_κ n (-s)).comp s (hasDerivAt_id s).neg
        rw [he] at h
        have hu := h.unique ((hasDerivAt_κ n s).const_mul ((-1:ℝ)^n))
        simp only [id_eq, mul_neg, mul_one] at hu
        rw [pow_succ]
        linarith

/-- Reflection in the real tilt parameter (as opposed to the already
certified parity in the Fourier integration variable). -/
theorem walks_raw_phase_reflection (s : ℝ) (N : ℕ) :
    ParityPair (rawPhase (-s) N) (rawPhase s N) := by
  intro j
  rw [raw_coefficient,raw_coefficient]
  by_cases hj : j<N+1
  · rw [if_pos hj,if_pos hj]
    by_cases hz : j=0
    · simp [hz]
    · rw [if_neg hz,if_neg hz]
      unfold ac
      rw [κc_ofReal,κc_ofReal,walks_cumulant_reflection (j+2) (by omega) s]
      push_cast
      rw [pow_add]
      norm_num
      <;> ring
  · simp [hj]

theorem walks_normalized_reflection (s : ℝ) (N L r j : ℕ) :
    normalizedCoeff (-s) N L r j =
      (-1:ℂ)^j*normalizedCoeff s N L r j := by
  unfold normalizedCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [parity_power (walks_raw_phase_reflection s N) m j,
    walks_kappa_two_even]
  ring

theorem walks_denominator_even (s : ℝ) (N : ℕ) :
    denominatorJet (-s) N = denominatorJet s N := by
  unfold denominatorJet
  apply Finset.sum_congr rfl
  intro j hj
  rw [walks_normalized_reflection,pow_mul]
  norm_num

theorem walks_numerator_odd (s : ℝ) (N : ℕ) :
    numeratorJet (-s) N = -numeratorJet s N := by
  unfold numeratorJet
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [walks_normalized_reflection,pow_add,pow_mul]
  norm_num
  <;> ring

/-- The canonical coefficients of every finite order inherit the
oddness of the logarithmic derivative of the centered density. -/
theorem walks_canonical_odd (k : ℕ) (y : ℝ)
    (hy : y ∈ Set.Ioo (-(1/2):ℝ) (1/2)) :
    canonicalF k (-y) = -canonicalF k y := by
  unfold canonicalF
  rw [walks_Ip_odd y hy]
  have he (s : ℝ) (N : ℕ) : derivativeJet (-s) N = -derivativeJet s N := by
    unfold derivativeJet quotientJet
    rw [walks_denominator_even,walks_numerator_odd,Complex.ofReal_neg,
      Polynomial.C_neg]
    ring
  rw [he,Polynomial.coeff_neg,Complex.neg_re]

end CanonicalReflection

/-- Every actual frozen canonical response has the manuscript's
quarter-period normalization. In particular this evaluates the
full f_2 term without a polynomial approximation of f_2. -/
theorem walks_frozen_phi (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) :
    b 0 a *
        (contourApply (f k) (γ a) (fun z => frozenKernel (b 0 a) z 0 (-1))).re =
      phi k (2*b 0 a) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hs : Continuous (symbol (b 0 a)) := by unfold symbol; fun_prop
  have hc : Continuous (fun θ : ℝ => canonicalF k (2*b 0 a*Real.cos θ)) := by
    have he : (fun θ : ℝ => canonicalF k (2*b 0 a*Real.cos θ)) =
        (fun θ : ℝ => (f k (symbol (b 0 a) θ)).re) := by
      funext θ
      rw [show f k (symbol (b 0 a) θ) =
        (canonicalF k (2*b 0 a*Real.cos θ):ℂ) from
          hp.2.2.1 k hk _ (walks_symbol_band b f γ hp a θ ha).2]
      simp
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hmem : symbol (b 0 a) θ ∈ U :=
      hband _ (walks_symbol_band b f γ hp a θ ha).1
    have hfk : ContinuousAt (f k) (symbol (b 0 a) θ) :=
      (hf k hk).continuousOn.continuousAt (hU.mem_nhds hmem)
    have hfs : ContinuousAt (f k ∘ symbol (b 0 a)) θ :=
      hfk.comp (hs.continuousAt : ContinuousAt (symbol (b 0 a)) θ)
    exact Complex.continuous_re.continuousAt.comp hfs
  have ho : ∀ y ∈ Set.Icc (-2*b 0 a) (2*b 0 a),
      canonicalF k (-y) = -canonicalF k y := by
    intro y hy
    exact walks_canonical_odd k y ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [walks_frozen_canonical b f γ hp a ha k hk,
    walks_canonical_fourier_real b f γ hp a ha k hk,
    walks_quarter_period (b 0 a) hb.le (canonicalF k) hc ho]
  unfold phi
  have he : (∫ u in (0:ℝ)..(Real.pi/2),
      2*b 0 a*Real.sin u*canonicalF k (2*b 0 a*Real.sin u)) =
      2*b 0 a * ∫ u in (0:ℝ)..(Real.pi/2),
        canonicalF k (2*b 0 a*Real.sin u)*Real.sin u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    ring
  rw [he]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The genuine f_1 insertion is reduced to the literal shift
response; the frozen f_2 contribution is evaluated exactly. -/
theorem walks_second_frozen_removed (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    b 0 a * actualG f γ (withoutTop b 2) a 2 +
      b 1 a * actualG f γ b a 1 =
      b 0 a * (contourApply (f 0) (γ a)
        (fun z => resolventJet (withoutTop b 2) a z 2 0 (-1))).re +
      b 0 a * (contourApply (f 1) (γ a)
        (fun z => resolventJet b a z 1 0 (-1))).re +
      b 1 a * (contourApply (f 0) (γ a)
        (fun z => resolventJet b a z 1 0 (-1))).re +
      b 1 a * (contourApply (f 1) (γ a)
        (fun z => frozenKernel (b 0 a) z 0 (-1))).re +
      phi 2 (2*b 0 a) := by
  unfold actualG
  rw [walks_second_contour_reduction b f γ hp a ha,
    walks_full_first_contour b f γ hp a ha]
  simp only [Complex.add_re]
  have he := walks_frozen_phi b f γ hp a ha 2 (by omega)
  linarith only [he]

section ActualCircleTransport
open AddCircle
open M12BilateralJacobi M12AnalyticResolvent
open M12GeneralContourComposition M12GeneralContourJets
open UniformLanczos.Theorem516FrozenInverse20261205
local instance : Fact (0 < 2*Real.pi) := ⟨by linarith [Real.pi_pos]⟩

/-- The same Plancherel representation used in the certified
frozen inverse, now for an arbitrary continuous circle multiplier. -/
def walksCircleVector (g : C(TCircle,ℂ)) : H :=
  reindexVector reflectIndex
    ((@fourierBasis (2*Real.pi) _).repr
      (ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ g))

theorem walks_circle_coefficient (g : C(TCircle,ℂ)) (i : ℤ) :
    walksCircleVector g i = fourierCoeff g (-i) := by
  change (@fourierBasis (2*Real.pi) _).repr
      (ContinuousMap.toLp (E:=ℂ) 2 haarAddCircle ℂ g) (-i) = _
  rw [fourierBasis_repr,fourierCoeff_toLp]

theorem walks_circle_integral (g : C(TCircle,ℂ)) (i : ℤ) :
    walksCircleVector g i =
      ∫ t : TCircle, fourier i t*g t ∂haarAddCircle := by
  rw [walks_circle_coefficient,fourierCoeff]
  simp only [neg_neg,smul_eq_mul]

theorem walks_circle_integrable (g : C(TCircle,ℂ)) (i : ℤ) :
    Integrable (fun t : TCircle => fourier i t*g t) haarAddCircle := by
  have hcont : Continuous (fun t : TCircle => fourier i t*g t) :=
    (fourier i).continuous.mul g.continuous
  simpa only [integrableOn_univ] using
    (hcont.continuousOn.integrableOn_compact (μ:=haarAddCircle) isCompact_univ)

/-- Literal Fourier multiplication by the frozen denominator. -/
def walksCircleDenMul (x : ℝ) (z : ℂ) (g : C(TCircle,ℂ)) : C(TCircle,ℂ) where
  toFun t := circleDen x z t*g t
  continuous_toFun :=
    (continuous_const.sub (continuous_const.mul
      ((fourier 1).continuous.add (fourier (-1)).continuous))).mul g.continuous

/-- The actual frozen Jacobi operator is diagonal in the same
Fourier representation, for arbitrary continuous multiplier data.
This is the operator identity, not a formal scalar replacement. -/
theorem walks_circle_denominator (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (g : C(TCircle,ℂ)) :
    (z • (1:Op)-J (frozenBonds x hx hx2)) (walksCircleVector g) =
      walksCircleVector (walksCircleDenMul x z g) := by
  apply lp.ext
  funext i
  change z*walksCircleVector g i -
      J (frozenBonds x hx hx2) (walksCircleVector g) i = _
  rw [J_apply]
  change z*walksCircleVector g i -
      ((x:ℂ)*walksCircleVector g (i-1)+(x:ℂ)*walksCircleVector g (i+1)) = _
  rw [walks_circle_integral g i,walks_circle_integral g (i-1),
    walks_circle_integral g (i+1),walks_circle_integral (walksCircleDenMul x z g) i,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul]
  rw [← integral_add ((walks_circle_integrable g (i-1)).const_mul _)
    ((walks_circle_integrable g (i+1)).const_mul _)]
  have hsub := integral_sub ((walks_circle_integrable g i).const_mul z)
    (((walks_circle_integrable g (i-1)).const_mul (x:ℂ)).add
      ((walks_circle_integrable g (i+1)).const_mul (x:ℂ)))
  change (∫ t : TCircle, z*(fourier i t*g t) -
    ((x:ℂ)*(fourier (i-1) t*g t)+(x:ℂ)*(fourier (i+1) t*g t)) ∂haarAddCircle) =
    (∫ t : TCircle, z*(fourier i t*g t) ∂haarAddCircle) -
      (∫ t : TCircle, (x:ℂ)*(fourier (i-1) t*g t)+
        (x:ℂ)*(fourier (i+1) t*g t) ∂haarAddCircle) at hsub
  rw [← hsub]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show i-1=i+(-1) by ring,fourier_add,fourier_add]
  change _ = fourier i t*(circleDen x z t*g t)
  unfold circleDen
  ring

def walksCircleDivide (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (g : C(TCircle,ℂ)) : C(TCircle,ℂ) where
  toFun t := g t/circleDen x z t
  continuous_toFun := g.continuous.div
    (continuous_const.sub (continuous_const.mul
      ((fourier 1).continuous.add (fourier (-1)).continuous)))
    (circle_den_ne x z hz)

/-- The true resolvent acts by division by the frozen denominator
on every continuous circle multiplier. -/
theorem walks_circle_resolvent (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (g : C(TCircle,ℂ)) :
    resolvent (J (frozenBonds x hx hx2)) z (walksCircleVector g) =
      walksCircleVector (walksCircleDivide x z
        (frozen_domain_avoids_symbol x hx z hz) g) := by
  let hs := frozen_domain_avoids_symbol x hx z hz
  let A := J (frozenBonds x hx hx2)
  let R := resolvent A z
  let v := walksCircleVector (walksCircleDivide x z hs g)
  have hmul : walksCircleDenMul x z (walksCircleDivide x z hs g) = g := by
    ext t
    change circleDen x z t*(g t/circleDen x z t) = g t
    field_simp [circle_den_ne x z hs t]
  have he := walks_circle_denominator x hx hx2 z (walksCircleDivide x z hs g)
  rw [hmul] at he
  change (z • (1:Op)-A) v = walksCircleVector g at he
  have h := congrArg (fun u : H => R u) he
  change (R*(z • (1:Op)-A)) v = R (walksCircleVector g) at h
  rw [(resolvent_inverse_equations A z
    (frozen_domain_resolvent x hx hx2 z hz)).2] at h
  change v = R (walksCircleVector g) at h
  exact h.symm

def walksCircleShift (g : C(TCircle,ℂ)) : C(TCircle,ℂ) where
  toFun t := (fourier (-1) t+fourier 1 t)*g t
  continuous_toFun := ((fourier (-1)).continuous.add (fourier 1).continuous).mul g.continuous

theorem walks_circle_shift (g : C(TCircle,ℂ)) (i : ℤ) :
    walksCircleVector (walksCircleShift g) i =
      walksCircleVector g (i-1)+walksCircleVector g (i+1) := by
  rw [walks_circle_integral,walks_circle_integral g (i-1),
    walks_circle_integral g (i+1),
    ← integral_add (walks_circle_integrable g (i-1))
      (walks_circle_integrable g (i+1))]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show i-1=i+(-1) by ring,fourier_add,fourier_add]
  change fourier i t*((fourier (-1) t+fourier 1 t)*g t) = _
  ring

/-- The exact shift response, evaluated as a second-pole Fourier
multiplier of the actual infinite-lattice resolvent. -/
theorem walks_shift_multiplier (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) :
    shiftResponse x z 0 (-1) =
      multiplierEntry x 2 (fun θ => mode θ*((2*Real.cos θ:ℝ):ℂ)) z := by
  let hs := frozen_domain_avoids_symbol x hx z hz
  let g := multiplierColumn x z (-1) hs
  let A := J (frozenBonds x hx hx2)
  let R := resolvent A z
  have hg (i : ℤ) : walksCircleVector g i = frozenKernel x z i (-1) :=
    inverse_column_literal x z (-1) i hs
  have hK (i j : ℤ) : entry R i j = frozenKernel x z i j :=
    (frozen_kernel_actual_inverse x hx hx2 z hs
      (frozen_domain_resolvent x hx hx2 z hz) i j).symm
  have he : shiftResponse x z 0 (-1) =
      R (walksCircleVector (walksCircleShift g)) 0 := by
    unfold shiftResponse
    rw [absolute_kernel_apply]
    apply tsum_congr
    intro m
    rw [hK,walks_circle_shift,hg,hg]
  rw [he]
  change resolvent (J (frozenBonds x hx hx2)) z
    (walksCircleVector (walksCircleShift g)) 0 = _
  rw [walks_circle_resolvent x hx hx2 z hz,
    walks_circle_coefficient,fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)]
  rw [show -Real.pi+2*Real.pi=Real.pi by ring]
  unfold multiplierEntry fourierNorm
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,one_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  change fourier (-(-(0:ℤ))) (θ:TCircle) *
    (((fourier (-1) (θ:TCircle)+fourier 1 (θ:TCircle)) *
      (fourier (-(-1:ℤ)) (θ:TCircle)/circleDen x z (θ:TCircle)))/
      circleDen x z (θ:TCircle)) = _
  have hT : fourier (-1) (θ:TCircle)+fourier 1 (θ:TCircle) =
      ((2*Real.cos θ:ℝ):ℂ) := by
    rw [mode_at_real,mode_at_real]
    simp only [Int.cast_one,Int.cast_neg,one_mul,neg_mul]
    rw [show -((θ:ℂ)*Complex.I) = ((-θ:ℝ):ℂ)*Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
    push_cast
    ring
  rw [hT,circle_den_at_real,neg_neg,mode_at_real,mode_at_real]
  unfold mode symbol
  have hd : z-((2*x*Real.cos θ:ℝ):ℂ) ≠ 0 := sub_ne_zero.mpr (hs θ)
  simp only [Int.cast_zero,Int.cast_one,zero_mul,Complex.exp_zero,one_mul]
  field_simp [hd]
  <;> ring

/-- Literal interval form of the actual Hilbert-space coefficients. -/
theorem walks_circle_interval (g : C(TCircle,ℂ)) (m : ℤ) :
    walksCircleVector g m = fourierNorm *
      ∫ θ in (-Real.pi)..Real.pi, fourier m (θ:TCircle)*g (θ:TCircle) := by
  rw [walks_circle_coefficient,fourierCoeff_eq_intervalIntegral _ _ (-Real.pi)]
  rw [show -Real.pi+2*Real.pi=Real.pi by ring]
  simp only [neg_neg,smul_eq_mul,Complex.real_smul,one_div,fourierNorm,
    Complex.ofReal_inv]

/-- Application of the ordinary derivative of the Fourier character
at the literal period 2π. -/
theorem walks_circle_mode_deriv (m : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => fourier m (t:TCircle))
      (Complex.I*(m:ℂ)*fourier m (θ:TCircle)) θ := by
  have h := hasDerivAt_fourier (2*Real.pi) m θ
  have he : 2*(Real.pi:ℂ)*Complex.I*(m:ℂ)/((2*Real.pi:ℝ):ℂ) *
      fourier m (θ:TCircle) = Complex.I*(m:ℂ)*fourier m (θ:TCircle) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  rw [he] at h
  exact h

/-- Fourier integration by parts on the actual circle: multiplication
by the lattice coordinate is i times the angular derivative. The
boundary term vanishes by periodicity; this also covers m=0. -/
theorem walks_circle_coordinate (g dg : C(TCircle,ℂ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (t:TCircle))
      (dg (θ:TCircle)) θ) (m : ℤ) :
    (m:ℂ)*walksCircleVector g m =
      Complex.I*walksCircleVector dg m := by
  let F : ℝ → ℂ := fun t => fourier m (t:TCircle)*g (t:TCircle)
  let P : ℝ → ℂ := fun t => Complex.I*(m:ℂ)*fourier m (t:TCircle)*g (t:TCircle)
  let Q : ℝ → ℂ := fun t => fourier m (t:TCircle)*dg (t:TCircle)
  have hF (θ : ℝ) : HasDerivAt F (P θ+Q θ) θ := by
    simpa only [F,P,Q] using (walks_circle_mode_deriv m θ).mul (hd θ)
  have hF0 : F (-Real.pi) = F Real.pi := by
    have he : ((-Real.pi:ℝ):TCircle) = (Real.pi:TCircle) := by
      have hh := AddCircle.coe_add_period (2*Real.pi) (-Real.pi)
      rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hh
      exact hh.symm
    simp only [F,he]
  have hc : Continuous (fun t : ℝ => (t:TCircle)) := AddCircle.continuous_mk' _
  have hP : Continuous P := by
    dsimp only [P]
    exact (continuous_const.mul ((fourier m).continuous.comp hc)).mul
      (g.continuous.comp hc)
  have hQ : Continuous Q := by
    dsimp only [Q]
    exact ((fourier m).continuous.comp hc).mul (dg.continuous.comp hc)
  have hiP : IntervalIntegrable P volume (-Real.pi) Real.pi :=
    hP.intervalIntegrable _ _
  have hiQ : IntervalIntegrable Q volume (-Real.pi) Real.pi :=
    hQ.intervalIntegrable _ _
  have hzero : (∫ t in (-Real.pi)..Real.pi, P t+Q t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF t) (hiP.add hiQ),← hF0,sub_self]
  rw [intervalIntegral.integral_add hiP hiQ] at hzero
  have hPval : (∫ t in (-Real.pi)..Real.pi, P t) =
      (Complex.I*(m:ℂ))*(∫ t in (-Real.pi)..Real.pi,
        fourier m (t:TCircle)*g (t:TCircle)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [P]
    ring
  rw [hPval] at hzero
  change Complex.I*(m:ℂ)*(∫ t in (-Real.pi)..Real.pi,
    fourier m (t:TCircle)*g (t:TCircle)) +
      (∫ t in (-Real.pi)..Real.pi, fourier m (t:TCircle)*dg (t:TCircle)) = 0 at hzero
  rw [walks_circle_interval g m,walks_circle_interval dg m]
  linear_combination (norm := skip) (-Complex.I*fourierNorm)*hzero
  ring_nf
  <;> rw [Complex.I_sq] <;> ring

/-- Applying the same actual Fourier coordinate identity twice gives
the quadratic coordinate, with the minus sign from i². -/
theorem walks_circle_coordinate_square (g dg ddg : C(TCircle,ℂ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (t:TCircle))
      (dg (θ:TCircle)) θ)
    (hdd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => dg (t:TCircle))
      (ddg (θ:TCircle)) θ) (m : ℤ) :
    (m:ℂ)^2*walksCircleVector g m = -walksCircleVector ddg m := by
  calc
    _ = (m:ℂ)*((m:ℂ)*walksCircleVector g m) := by ring
    _ = Complex.I*((m:ℂ)*walksCircleVector dg m) := by
      rw [walks_circle_coordinate g dg hd m]
      ring
    _ = _ := by
      rw [walks_circle_coordinate dg ddg hdd m,← mul_assoc,Complex.I_mul_I,neg_one_mul]

def walksCircleLeft (g : C(TCircle,ℂ)) : C(TCircle,ℂ) where
  toFun t := fourier (-1) t*g t
  continuous_toFun := (fourier (-1)).continuous.mul g.continuous

def walksCircleRight (g : C(TCircle,ℂ)) : C(TCircle,ℂ) where
  toFun t := fourier 1 t*g t
  continuous_toFun := (fourier 1).continuous.mul g.continuous

theorem walks_circle_left (g : C(TCircle,ℂ)) (m : ℤ) :
    walksCircleVector (walksCircleLeft g) m = walksCircleVector g (m-1) := by
  rw [walks_circle_integral,walks_circle_integral]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show m-1=m+(-1) by ring,fourier_add]
  change fourier m t*(fourier (-1) t*g t) = _
  ring

theorem walks_circle_right (g : C(TCircle,ℂ)) (m : ℤ) :
    walksCircleVector (walksCircleRight g) m = walksCircleVector g (m+1) := by
  rw [walks_circle_integral,walks_circle_integral]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [fourier_add]
  change fourier m t*(fourier 1 t*g t) = _
  ring

/-- The weighted bond coordinates are not both centered at the same
lattice site. This explicit formula retains the +1 on the right
bond and therefore the boundary-independent spatial correction. -/
theorem walks_circle_weighted_bonds (g dg : C(TCircle,ℂ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (t:TCircle))
      (dg (θ:TCircle)) θ) (m : ℤ) :
    (m:ℂ)*walksCircleVector g (m-1) +
      ((m+1:ℤ):ℂ)*walksCircleVector g (m+1) =
      walksCircleVector g (m-1) +
        Complex.I*(walksCircleVector dg (m-1)+walksCircleVector dg (m+1)) := by
  have hl := walks_circle_coordinate g dg hd (m-1)
  have hr := walks_circle_coordinate g dg hd (m+1)
  push_cast at hl hr ⊢
  linear_combination hl + hr

/-- Quadratic single insertion in angular variables. The first
derivative term originates from the left bond's shifted coordinate. -/
theorem walks_circle_quadratic_bonds (g dg ddg : C(TCircle,ℂ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (t:TCircle))
      (dg (θ:TCircle)) θ)
    (hdd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => dg (t:TCircle))
      (ddg (θ:TCircle)) θ) (m : ℤ) :
    (m:ℂ)^2*walksCircleVector g (m-1) +
      ((m+1:ℤ):ℂ)^2*walksCircleVector g (m+1) =
      walksCircleVector g (m-1) + 2*Complex.I*walksCircleVector dg (m-1) -
        (walksCircleVector ddg (m-1)+walksCircleVector ddg (m+1)) := by
  have hl := walks_circle_coordinate g dg hd (m-1)
  have hll := walks_circle_coordinate_square g dg ddg hd hdd (m-1)
  have hrr := walks_circle_coordinate_square g dg ddg hd hdd (m+1)
  push_cast at hl hll hrr ⊢
  linear_combination hll + hrr + 2*hl

/-- Linear operations in the actual circle representation. -/
theorem walks_circle_add (g h : C(TCircle,ℂ)) (m : ℤ) :
    walksCircleVector (g+h) m = walksCircleVector g m+walksCircleVector h m := by
  rw [walks_circle_integral,walks_circle_integral g m,walks_circle_integral h m]
  rw [← integral_add (walks_circle_integrable g m) (walks_circle_integrable h m)]
  apply integral_congr_ae
  filter_upwards [] with t
  change fourier m t*(g t+h t) = fourier m t*g t+fourier m t*h t
  ring

theorem walks_circle_smul (c : ℂ) (g : C(TCircle,ℂ)) (m : ℤ) :
    walksCircleVector (c • g) m = c*walksCircleVector g m := by
  rw [walks_circle_integral,walks_circle_integral g m,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  change fourier m t*(c*g t) = c*(fourier m t*g t)
  ring

/-- Exact angular operators for the bond coordinates of degree one
and two. These act on continuous representatives of the genuine
Hilbert-space coefficient vectors. -/
def walksCircleWeighted (g dg : C(TCircle,ℂ)) : C(TCircle,ℂ) :=
  walksCircleLeft g + Complex.I • walksCircleShift dg

def walksCircleQuadratic (g dg ddg : C(TCircle,ℂ)) : C(TCircle,ℂ) :=
  (walksCircleLeft g + (2*Complex.I) • walksCircleLeft dg) +
    (-1:ℂ) • walksCircleShift ddg

theorem walks_circle_weighted_coeff (g dg : C(TCircle,ℂ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (t:TCircle))
      (dg (θ:TCircle)) θ) (m : ℤ) :
    walksCircleVector (walksCircleWeighted g dg) m =
      (m:ℂ)*walksCircleVector g (m-1) +
        ((m+1:ℤ):ℂ)*walksCircleVector g (m+1) := by
  unfold walksCircleWeighted
  rw [walks_circle_add,walks_circle_smul,walks_circle_left,walks_circle_shift]
  exact (walks_circle_weighted_bonds g dg hd m).symm

theorem walks_circle_quadratic_coeff (g dg ddg : C(TCircle,ℂ))
    (hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => g (t:TCircle))
      (dg (θ:TCircle)) θ)
    (hdd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => dg (t:TCircle))
      (ddg (θ:TCircle)) θ) (m : ℤ) :
    walksCircleVector (walksCircleQuadratic g dg ddg) m =
      (m:ℂ)^2*walksCircleVector g (m-1) +
        ((m+1:ℤ):ℂ)^2*walksCircleVector g (m+1) := by
  unfold walksCircleQuadratic
  rw [walks_circle_add,walks_circle_add,walks_circle_smul,walks_circle_smul,
    walks_circle_left,walks_circle_left,walks_circle_shift,
    walks_circle_quadratic_bonds g dg ddg hd hdd m]
  ring

/-- A literal kernel insertion acting on an actual Fourier vector.
This permits polynomial bond weights without claiming that the
unbounded weighted shift is a bounded operator on all of l². -/
theorem walks_circle_insertion (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (g u : C(TCircle,ℂ))
    (v : ℤ → ℝ) (i : ℤ)
    (hu : ∀ m : ℤ, walksCircleVector u m =
      (v m:ℂ)*walksCircleVector g (m-1) +
        (v (m+1):ℂ)*walksCircleVector g (m+1)) :
    (∑' m : ℤ, frozenKernel x z i m *
      ((v m:ℂ)*walksCircleVector g (m-1) +
        (v (m+1):ℂ)*walksCircleVector g (m+1))) =
      walksCircleVector (walksCircleDivide x z
        (frozen_domain_avoids_symbol x hx z hz) u) i := by
  let A := J (frozenBonds x hx hx2)
  let R := resolvent A z
  have hK (m : ℤ) : entry R i m = frozenKernel x z i m :=
    (frozen_kernel_actual_inverse x hx hx2 z
      (frozen_domain_avoids_symbol x hx z hz)
      (frozen_domain_resolvent x hx hx2 z hz) i m).symm
  have he := congrArg (fun v : H => v i) (walks_circle_resolvent x hx hx2 z hz u)
  change R (walksCircleVector u) i =
    walksCircleVector (walksCircleDivide x z
      (frozen_domain_avoids_symbol x hx z hz) u) i at he
  rw [← he,absolute_kernel_apply]
  apply tsum_congr
  intro m
  rw [hK m,hu m]

/-- Algebra of smooth angular multipliers with the single primitive
inverse denominator. The syntax supplies the actual differentiated
functions rather than assuming differentiability of an unknown
Fourier representative. -/
inductive WalksAngularExpr where
  | scalar : ℂ → WalksAngularExpr
  | character : ℤ → WalksAngularExpr
  | inverseDen : WalksAngularExpr
  | plus : WalksAngularExpr → WalksAngularExpr → WalksAngularExpr
  | times : WalksAngularExpr → WalksAngularExpr → WalksAngularExpr

def walksEval (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) :
    WalksAngularExpr → C(TCircle,ℂ)
  | .scalar c => ContinuousMap.const _ c
  | .character n => ⟨fourier n,(fourier n).continuous⟩
  | .inverseDen => walksCircleDivide x z hz (ContinuousMap.const _ 1)
  | .plus g h => walksEval x z hz g + walksEval x z hz h
  | .times g h => walksEval x z hz g * walksEval x z hz h

def walksAngularDeriv (x : ℝ) : WalksAngularExpr → WalksAngularExpr
  | .scalar _ => .scalar 0
  | .character n => .times (.scalar (Complex.I*(n:ℂ))) (.character n)
  | .inverseDen =>
      .times (.times (.scalar ((x:ℂ)*Complex.I))
        (.plus (.character 1) (.times (.scalar (-1)) (.character (-1)))))
        (.times .inverseDen .inverseDen)
  | .plus g h => .plus (walksAngularDeriv x g) (walksAngularDeriv x h)
  | .times g h =>
      .plus (.times (walksAngularDeriv x g) h) (.times g (walksAngularDeriv x h))

/-- The recursive angular derivation is the true derivative of each
smooth rational circle multiplier. In particular, its second
iterate is legitimate on every point of the admissible contour. -/
theorem walks_angular_deriv_correct (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (g : WalksAngularExpr) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => walksEval x z hz g (t:TCircle))
      (walksEval x z hz (walksAngularDeriv x g) (θ:TCircle)) θ := by
  induction g with
  | scalar c =>
    simpa [walksEval,walksAngularDeriv] using (hasDerivAt_const θ c)
  | character n =>
    simpa [walksEval,walksAngularDeriv] using walks_circle_mode_deriv n θ
  | inverseDen =>
    let D : ℝ → ℂ := fun t => circleDen x z (t:TCircle)
    let d : ℂ := -(x:ℂ)*Complex.I*
      (fourier 1 (θ:TCircle)-fourier (-1) (θ:TCircle))
    have hd : HasDerivAt D d θ := by
      have h := (((walks_circle_mode_deriv 1 θ).add
        (walks_circle_mode_deriv (-1) θ)).const_mul (x:ℂ)).const_sub z
      have he : -( (x:ℂ) *
        (Complex.I*((1:ℤ):ℂ)*fourier 1 (θ:TCircle)+
          Complex.I*((-1:ℤ):ℂ)*fourier (-1) (θ:TCircle))) = d := by
        dsimp only [d]
        push_cast
        ring
      rw [he] at h
      exact h
    have hn : D θ ≠ 0 := circle_den_ne x z hz (θ:TCircle)
    have hi : HasDerivAt (fun u : ℂ => u⁻¹) (-((D θ)^2)⁻¹) (D θ) :=
      hasDerivAt_inv hn
    have h : HasDerivAt (fun t : ℝ => (D t)⁻¹)
        ((-((D θ)^2)⁻¹)*d) θ := by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using hi.scomp θ hd
    have he : (-((D θ)^2)⁻¹)*d =
        walksEval x z hz (walksAngularDeriv x .inverseDen) (θ:TCircle) := by
      simp only [walksAngularDeriv,walksEval,ContinuousMap.mul_apply,
        ContinuousMap.add_apply,ContinuousMap.const_apply]
      change (-((D θ)^2)⁻¹)*d =
        ((x:ℂ)*Complex.I*(fourier 1 (θ:TCircle)+
          (-1)*fourier (-1) (θ:TCircle))) *
          ((1/D θ)*(1/D θ))
      dsimp only [d]
      field_simp [hn]
      <;> ring
    rw [he] at h
    simpa only [walksEval,walksCircleDivide,ContinuousMap.coe_mk,
      ContinuousMap.const_apply,one_div] using h
  | plus g h hg hh =>
    exact hg.add hh
  | times g h hg hh =>
    exact hg.mul hh

def walksAngularShift (g : WalksAngularExpr) : WalksAngularExpr :=
  .times (.plus (.character (-1)) (.character 1)) g

def walksAngularWeighted (x : ℝ) (g : WalksAngularExpr) : WalksAngularExpr :=
  .plus (.times (.character (-1)) g)
    (.times (.scalar Complex.I) (walksAngularShift (walksAngularDeriv x g)))

def walksAngularQuadratic (x : ℝ) (g : WalksAngularExpr) : WalksAngularExpr :=
  .plus (.plus (.times (.character (-1)) g)
    (.times (.scalar (2*Complex.I))
      (.times (.character (-1)) (walksAngularDeriv x g))))
    (.times (.scalar (-1))
      (walksAngularShift (walksAngularDeriv x (walksAngularDeriv x g))))

theorem walks_eval_shift (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (g : WalksAngularExpr) :
    walksEval x z hz (walksAngularShift g) =
      walksCircleShift (walksEval x z hz g) := by
  ext t
  rfl

theorem walks_eval_weighted (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (g : WalksAngularExpr) :
    walksEval x z hz (walksAngularWeighted x g) =
      walksCircleWeighted (walksEval x z hz g)
        (walksEval x z hz (walksAngularDeriv x g)) := by
  ext t
  rfl

theorem walks_eval_quadratic (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (g : WalksAngularExpr) :
    walksEval x z hz (walksAngularQuadratic x g) =
      walksCircleQuadratic (walksEval x z hz g)
        (walksEval x z hz (walksAngularDeriv x g))
        (walksEval x z hz (walksAngularDeriv x (walksAngularDeriv x g))) := by
  ext t
  rfl

/-- The affine and quadratic insertions now have actual rational
angular representatives on the whole frozen exterior. -/
def walksAngularBond (x c p v : ℝ) (g : WalksAngularExpr) : WalksAngularExpr :=
  .plus (.plus (.times (.scalar (c:ℂ)) (walksAngularShift g))
      (.times (.scalar (p:ℂ)) (walksAngularWeighted x g)))
    (.times (.scalar (v:ℂ)) (walksAngularQuadratic x g))

theorem walks_angular_bond_coeff (x c p v : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ)) (g : WalksAngularExpr) (m : ℤ) :
    walksCircleVector (walksEval x z hz (walksAngularBond x c p v g)) m =
      ((c+p*(m:ℝ)+v*(m:ℝ)^2:ℝ):ℂ)*
        walksCircleVector (walksEval x z hz g) (m-1) +
      ((c+p*((m+1:ℤ):ℝ)+v*((m+1:ℤ):ℝ)^2:ℝ):ℂ)*
        walksCircleVector (walksEval x z hz g) (m+1) := by
  let G := walksEval x z hz g
  let Gd := walksEval x z hz (walksAngularDeriv x g)
  let Gdd := walksEval x z hz (walksAngularDeriv x (walksAngularDeriv x g))
  have hd := walks_angular_deriv_correct x z hz g
  have hdd := walks_angular_deriv_correct x z hz (walksAngularDeriv x g)
  have he : walksEval x z hz (walksAngularBond x c p v g) =
      ((c:ℂ) • walksCircleShift G+(p:ℂ) • walksCircleWeighted G Gd)+
        (v:ℂ) • walksCircleQuadratic G Gd Gdd := by
    ext t
    rfl
  rw [he,walks_circle_add,walks_circle_add,walks_circle_smul,walks_circle_smul,
    walks_circle_smul,walks_circle_shift,walks_circle_weighted_coeff G Gd hd,
    walks_circle_quadratic_coeff G Gd Gdd hd hdd]
  dsimp only [G]
  push_cast
  ring
/-- A literal resolvent application to a polynomial-coordinate
insertion is the corresponding rational angular expression. -/
theorem walks_angular_insertion (x c p v : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) (g : WalksAngularExpr) (i : ℤ) :
    let hs := frozen_domain_avoids_symbol x hx z hz
    let G := walksEval x z hs g
    (∑' m : ℤ, frozenKernel x z i m *
      (((c+p*(m:ℝ)+v*(m:ℝ)^2:ℝ):ℂ)*walksCircleVector G (m-1) +
        ((c+p*((m+1:ℤ):ℝ)+v*((m+1:ℤ):ℝ)^2:ℝ):ℂ)*
          walksCircleVector G (m+1))) =
      walksCircleVector (walksEval x z hs
        (.times .inverseDen (walksAngularBond x c p v g))) i := by
  dsimp only
  let hs := frozen_domain_avoids_symbol x hx z hz
  let G := walksEval x z hs g
  let U := walksEval x z hs (walksAngularBond x c p v g)
  have hu := walks_angular_bond_coeff x c p v z hs g
  have he := walks_circle_insertion x hx hx2 z hz G U
    (fun m => c+p*(m:ℝ)+v*(m:ℝ)^2) i hu
  have hU : walksCircleDivide x z hs U =
      walksEval x z hs (.times .inverseDen (walksAngularBond x c p v g)) := by
    ext t
    change U t/circleDen x z t = (1/circleDen x z t)*U t
    ring
  rw [hU] at he
  exact he

/-- Explicit angular representatives of the first two actual
resolvent jets, with all spatial insertions retained. -/
def walksAngularZero (j : ℤ) : WalksAngularExpr :=
  .times (.character (-j)) .inverseDen

def walksAngularOne (b : Profiles) (a : ℝ) (j : ℤ) : WalksAngularExpr :=
  .times .inverseDen (walksAngularBond (b 0 a) (b 1 a)
    (deriv (b 0) a) 0 (walksAngularZero j))

def walksAngularTwo (b : Profiles) (a : ℝ) (j : ℤ) : WalksAngularExpr :=
  .plus (.times .inverseDen (walksAngularBond (b 0 a) (b 1 a)
      (deriv (b 0) a) 0 (walksAngularOne b a j)))
    (.times .inverseDen (walksAngularBond (b 0 a) (b 2 a)
      (deriv (b 1) a) (iteratedDeriv 2 (b 0) a/2) (walksAngularZero j)))

theorem walks_angular_zero_actual (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) (i j : ℤ) :
    resolventJet b a z 0 i j =
      walksCircleVector (walksEval (b 0 a) z
        (frozen_domain_avoids_symbol (b 0 a) h0 z hz) (walksAngularZero j)) i := by
  let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
  have he : walksEval (b 0 a) z hs (walksAngularZero j) =
      multiplierColumn (b 0 a) z j hs := by
    ext t
    change fourier (-j) t*(1/circleDen (b 0 a) z t) =
      fourier (-j) t/circleDen (b 0 a) z t
    ring
  rw [resolvent_zero]
  change _ = walksCircleVector (walksEval (b 0 a) z hs (walksAngularZero j)) i
  rw [he]
  exact (inverse_column_literal (b 0 a) z j i hs).symm

theorem walks_angular_one_actual (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) (i j : ℤ) :
    resolventJet b a z 1 i j =
      walksCircleVector (walksEval (b 0 a) z
        (frozen_domain_avoids_symbol (b 0 a) h0 z hz) (walksAngularOne b a j)) i := by
  rw [resolventJet]
  let F : Fin 1 → ℂ := fun k => resolventStep b a z (k.val+1)
      (resolventJet b a z (0-k.val)) i j
  change (∑ k : Fin 1, F k) = _
  rw [Fin.sum_univ_one]
  change resolventStep b a z 1 (resolventJet b a z 0) i j = _
  unfold resolventStep
  simp_rw [walks_angular_zero_actual b a h0 z hz,
    UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_one]
  have he := walks_angular_insertion (b 0 a) (b 1 a) (deriv (b 0) a) 0
    h0 h1 z hz (walksAngularZero j) i
  simpa [walksAngularOne,zero_mul,add_zero,mul_comm] using he

set_option maxHeartbeats 20000000 in
/-- Exact assembly of the second-order *kernel* on the actual
infinite lattice. This is a rational angular formula, not an
identity restricted to polynomial test functions. -/
theorem walks_angular_two_actual (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) (i j : ℤ) :
    resolventJet b a z 2 i j =
      walksCircleVector (walksEval (b 0 a) z
        (frozen_domain_avoids_symbol (b 0 a) h0 z hz) (walksAngularTwo b a j)) i := by
  let x := b 0 a
  let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
  let G0 := walksEval x z hs (walksAngularZero j)
  let G1 := walksEval x z hs (walksAngularOne b a j)
  let c := b 1 a
  let p := deriv (b 0) a
  let k := b 2 a
  let q := deriv (b 1) a
  let v := iteratedDeriv 2 (b 0) a/2
  let V1 : ℤ → ℝ := fun m => c+p*(m:ℝ)+0*(m:ℝ)^2
  let V2 : ℤ → ℝ := fun m => k+q*(m:ℝ)+v*(m:ℝ)^2
  let E1 : WalksAngularExpr := .times .inverseDen
    (walksAngularBond x c p 0 (walksAngularOne b a j))
  let E2 : WalksAngularExpr := .times .inverseDen
    (walksAngularBond x k q v (walksAngularZero j))
  have hG0 (m : ℤ) : frozenKernel x z m j =
      walksCircleVector G0 m := by
    have hh := walks_angular_zero_actual b a h0 z hz m j
    simpa only [resolvent_zero] using hh
  have hG1 (m : ℤ) : resolventJet b a z 1 m j =
      walksCircleVector G1 m :=
    walks_angular_one_actual b a h0 h1 z hz m j
  have hB1 (m : ℤ) : bondJet b a 1 m = V1 m := by
    rw [UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_one]
    dsimp only [V1,c,p]
    ring
  have hB2 (m : ℤ) : bondJet b a 2 m = V2 m := by
    rw [UniformLanczos.Theorem516ActualPairProducts20261206.actual_bond_jet_two]
    dsimp only [V2,k,q,v]
    ring
  have hstep1 : resolventStep b a z 1 (resolventJet b a z 1) i j =
      walksCircleVector (walksEval x z hs E1) i := by
    calc
      _ = ∑' m : ℤ, frozenKernel x z i m *
          ((V1 m:ℂ)*walksCircleVector G1 (m-1) +
           (V1 (m+1):ℂ)*walksCircleVector G1 (m+1)) := by
        unfold resolventStep
        apply tsum_congr
        intro m
        rw [hB1 m,hB1 (m+1),hG1 (m-1),hG1 (m+1)]
      _ = _ := walks_angular_insertion x c p 0 h0 h1 z hz
        (walksAngularOne b a j) i
  have hstep2 : resolventStep b a z 2 (frozenKernel x z) i j =
      walksCircleVector (walksEval x z hs E2) i := by
    calc
      _ = ∑' m : ℤ, frozenKernel x z i m *
          ((V2 m:ℂ)*walksCircleVector G0 (m-1) +
           (V2 (m+1):ℂ)*walksCircleVector G0 (m+1)) := by
        unfold resolventStep
        apply tsum_congr
        intro m
        rw [hB2 m,hB2 (m+1),hG0 (m-1),hG0 (m+1)]
      _ = _ := walks_angular_insertion x k q v h0 h1 z hz
        (walksAngularZero j) i
  calc
    _ = resolventStep b a z 1 (resolventJet b a z 1) i j +
        resolventStep b a z 2 (frozenKernel x z) i j :=
      walks_second_jet_expansion b a z i j
    _ = walksCircleVector (walksEval x z hs E1) i +
        walksCircleVector (walksEval x z hs E2) i :=
      congrArg₂ (fun u w : ℂ => u+w) hstep1 hstep2
    _ = walksCircleVector (walksEval x z hs E1 + walksEval x z hs E2) i :=
      (walks_circle_add (walksEval x z hs E1) (walksEval x z hs E2) i).symm
    _ = _ := rfl

end ActualCircleTransport

/-- The literal first spatially constant insertion, after the
actual Cauchy contour is evaluated, is a derivative response of
the holomorphic weight, not merely a monomial identity. -/
theorem walks_shift_cauchy (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) :
    contourApply (f k) (γ a) (fun z => shiftResponse (b 0 a) z 0 (-1)) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        (mode θ*((2*Real.cos θ:ℝ):ℂ))*deriv (f k) (symbol (b 0 a) θ) := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have he : contourApply (f k) (γ a) (fun z => shiftResponse (b 0 a) z 0 (-1)) =
      contourApply (f k) (γ a) (multiplierEntry (b 0 a) 2
        (fun θ => mode θ*((2*Real.cos θ:ℝ):ℂ))) := by
    unfold contourApply
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hz : γ a t ∈ frozenDomain (b 0 a) := by
      intro hz
      obtain ⟨y,hy,he⟩ := hz
      exact (hpath t ht').2 y hy he.symm
    change f k (γ a t)*shiftResponse (b 0 a) (γ a t) 0 (-1)*deriv (γ a) t =
      f k (γ a t)*multiplierEntry (b 0 a) 2
        (fun θ => mode θ*((2*Real.cos θ:ℝ):ℂ)) (γ a t)*deriv (γ a) t
    rw [walks_shift_multiplier (b 0 a) hb.le (by linarith) (γ a t) hz]
  rw [he]
  apply literal_cauchy_evaluation
  · exact walks_cauchy_product_integrable b f γ hp a ha k hk 2
      (fun θ => mode θ*((2*Real.cos θ:ℝ):ℂ)) (by unfold mode; fun_prop)
  · intro θ hθ
    exact walks_scalar_cauchy_two b f γ hp a ha k hk θ

/-- The actual normalized contour functional for an arbitrary pole
order. The exponent n+1 is used so that n is the derivative order. -/
def walksPole (g : ℂ → ℂ) (γ : ℝ → ℂ) (w : ℂ) (n : ℕ) : ℂ :=
  contourNorm * ∫ t in (0:ℝ)..1,
    g (γ t)*((γ t-w)⁻¹)^(n+1)*deriv γ t

theorem walks_pole_integrable (U : Set ℂ) (g : ℂ → ℂ)
    (hg : ContinuousOn g U) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (w : ℂ) (hpath : MapsTo γ (Set.Icc (0:ℝ) 1) U)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ≠ w) (n : ℕ) :
    IntervalIntegrable (fun t => g (γ t)*((γ t-w)⁻¹)^n*deriv γ t)
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  have hi : ContinuousOn (fun t => (γ t-w)⁻¹) (Set.Icc (0:ℝ) 1) :=
    (hγ.continuous.continuousOn.sub continuousOn_const).inv₀
      (fun t ht => sub_ne_zero.mpr (hn t ht))
  exact ((hg.comp hγ.continuous.continuousOn hpath).mul (hi.pow n)).mul
    (hγ.continuous_deriv (by norm_num)).continuousOn

/-- Reuse the certified convex primitive and the prescribed winding
number for a general holomorphic numerator, including its derivatives. -/
theorem walks_pole_zero (U : Set ℂ) (hU : IsOpen U) (hconv : Convex ℝ U)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (w : ℂ) (hw : w ∈ U)
    (hclose : γ 0 = γ 1) (hpath : MapsTo γ (Set.Icc (0:ℝ) 1) U)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ≠ w)
    (hindex : contourNorm * (∫ t in (0:ℝ)..1, (γ t-w)⁻¹*deriv γ t) = 1) :
    walksPole g γ w 0 = g w := by
  have hr : DifferentiableOn ℂ (dslope g w) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hw)).mpr hg
  have hi : IntervalIntegrable (fun t => dslope g w (γ t)*deriv γ t)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact (hr.continuousOn.comp hγ.continuous.continuousOn hpath).mul
      (hγ.continuous_deriv (by norm_num)).continuousOn
  have hj : IntervalIntegrable (fun t => g w*((γ t-w)⁻¹*deriv γ t))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    exact continuousOn_const.mul
      (((hγ.continuous.continuousOn.sub continuousOn_const).inv₀
        (fun t ht => sub_ne_zero.mpr (hn t ht))).mul
        (hγ.continuous_deriv (by norm_num)).continuousOn)
  have he : (∫ t in (0:ℝ)..1, g (γ t)*(γ t-w)⁻¹*deriv γ t) =
      ∫ t in (0:ℝ)..1, g w*((γ t-w)⁻¹*deriv γ t) +
        dslope g w (γ t)*deriv γ t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    change g (γ t)*(γ t-w)⁻¹*deriv γ t =
      g w*((γ t-w)⁻¹*deriv γ t)+dslope g w (γ t)*deriv γ t
    rw [dslope_of_ne g (hn t ht')]
    simp only [slope,vsub_eq_sub,smul_eq_mul,div_eq_mul_inv]
    ring
  have hz := walks_closed_regular_integral U hU hconv _ hr γ hγ hclose hpath
  unfold walksPole
  simp only [zero_add,pow_one]
  rw [he,intervalIntegral.integral_add hj hi,intervalIntegral.integral_const_mul,
    hz,add_zero,mul_left_comm contourNorm (g w),hindex,mul_one]

/-- Integration by parts along the prescribed closed contour lowers
the pole order while differentiating the actual holomorphic weight.
No circular-contour or star-shaped Taylor disk restriction is added. -/
theorem walks_pole_step (U : Set ℂ) (hU : IsOpen U)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (w : ℂ)
    (hclose : γ 0 = γ 1) (hpath : MapsTo γ (Set.Icc (0:ℝ) 1) U)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ≠ w) (n : ℕ) :
    ((n+1:ℕ):ℂ)*walksPole g γ w (n+1) =
      walksPole (deriv g) γ w n := by
  let F : ℝ → ℂ := fun t => g (γ t)*((γ t-w)⁻¹)^(n+1)
  let P : ℝ → ℂ := fun t => deriv g (γ t)*((γ t-w)⁻¹)^(n+1)*deriv γ t
  let Q : ℝ → ℂ := fun t => g (γ t)*((γ t-w)⁻¹)^(n+2)*deriv γ t
  let c : ℂ := ((n+1:ℕ):ℂ)
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F (P t-c*Q t) t := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hγ' := ((hγ.differentiable (by norm_num)) t).hasDerivAt
    have hg' := ((hg.differentiableAt (hU.mem_nhds (hpath ht'))).hasDerivAt).scomp t hγ'
    have hg'' : HasDerivAt (fun u : ℝ => g (γ u))
        (deriv g (γ t)*deriv γ t) t := by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using hg'
    have hi : HasDerivAt (fun u : ℂ => u⁻¹)
        (-((γ t-w)^2)⁻¹) (γ t-w) :=
      hasDerivAt_inv (sub_ne_zero.mpr (hn t ht'))
    have hi' : HasDerivAt (fun u : ℝ => (γ u-w)⁻¹)
        (-((γ t-w)⁻¹)^2*deriv γ t) t := by
      simpa only [Function.comp_def,smul_eq_mul,mul_comm,inv_pow] using
        hi.scomp t (hγ'.sub_const w)
    have hp := hi'.fun_pow (n+1)
    have hprod := hg''.mul hp
    convert hprod using 1
    dsimp only [P,Q,c]
    simp only [Nat.add_sub_cancel]
    simp only [show n+2=n+1+1 by omega,pow_succ]
    ring
  have hiP : IntervalIntegrable P volume 0 1 :=
    walks_pole_integrable U (deriv g) (hg.deriv hU).continuousOn γ hγ w hpath hn (n+1)
  have hiQ : IntervalIntegrable Q volume 0 1 :=
    walks_pole_integrable U g hg.continuousOn γ hγ w hpath hn (n+2)
  have hzero : (∫ t in (0:ℝ)..1, P t-c*Q t)=0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hiP.sub (hiQ.const_mul c))]
    simp only [F,hclose,sub_self]
  rw [intervalIntegral.integral_sub hiP (hiQ.const_mul c),
    intervalIntegral.integral_const_mul,sub_eq_zero] at hzero
  unfold walksPole
  change c*(contourNorm*(∫ t in (0:ℝ)..1, Q t)) =
    contourNorm*(∫ t in (0:ℝ)..1, P t)
  rw [hzero]
  ring

/-- Apply the lower-pole identity successively, with all derivative
orders justified on the same actual holomorphic neighborhood. -/
theorem walks_pole_all (U : Set ℂ) (hU : IsOpen U) (hconv : Convex ℝ U)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (w : ℂ) (hw : w ∈ U)
    (hclose : γ 0 = γ 1) (hpath : MapsTo γ (Set.Icc (0:ℝ) 1) U)
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ≠ w)
    (hindex : contourNorm * (∫ t in (0:ℝ)..1, (γ t-w)⁻¹*deriv γ t) = 1)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) (n : ℕ) :
    walksPole g γ w n = iteratedDeriv n g w/(n.factorial:ℂ) := by
  induction n generalizing g with
  | zero =>
    rw [walks_pole_zero U hU hconv g hg γ hγ w hw hclose hpath hn hindex]
    simp
  | succ n ih =>
    have he := walks_pole_step U hU g hg γ hγ w hclose hpath hn n
    rw [ih (deriv g) (hg.deriv hU)] at he
    rw [iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
    have hN : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have hF : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    apply (eq_div_iff (mul_ne_zero hN hF)).2
    calc
      walksPole g γ w (n+1)*(((n+1:ℕ):ℂ)*(n.factorial:ℂ)) =
          (((n+1:ℕ):ℂ)*walksPole g γ w (n+1))*(n.factorial:ℂ) := by ring
      _ = iteratedDeriv n (deriv g) w := by rw [he,div_mul_cancel₀ _ hF]

/-- The certified Cauchy adapter for every higher pole of the
actual angular representation. -/
theorem walks_scalar_cauchy_all (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (θ : ℝ) (n : ℕ) :
    scalarCauchy (f k) (γ a) (b 0 a) θ (n+1) =
      iteratedDeriv n (f k) (symbol (b 0 a) θ)/(n.factorial:ℂ) := by
  obtain ⟨hy,hy'⟩ := walks_symbol_band b f γ hp a θ ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  let y := 2*b 0 a*Real.cos θ
  let w : ℂ := (y:ℂ)
  have hw : w ∈ U := hband y hy
  have hmap : MapsTo (γ a) (Set.Icc (0:ℝ) 1) U :=
    fun t ht => (hpath t ht).1
  have hn : ∀ t ∈ Set.Icc (0:ℝ) 1, γ a t ≠ w :=
    fun t ht => (hpath t ht).2 y hy
  have he := walks_pole_all U hU hconv (γ a) hcd w hw hclose hmap hn
    (hindex y hy).2 (f k) (hf k hk).differentiableOn n
  simpa only [walksPole,scalarCauchy,symbol,div_eq_mul_inv,inv_pow,w,y] using he

/-- Exchange the actual contour and angular integrations for any
higher pole. The integrable majorant is already certified, and the
numerator is the actual canonical holomorphic extension. -/
theorem walks_multiplier_cauchy_all (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (n : ℕ) (w : ℝ → ℂ)
    (hw : Continuous w) :
    contourApply (f k) (γ a) (multiplierEntry (b 0 a) (n+1) w) =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        w θ*(iteratedDeriv n (f k) (symbol (b 0 a) θ)/(n.factorial:ℂ)) := by
  apply literal_cauchy_evaluation
  · exact walks_cauchy_product_integrable b f γ hp a ha k hk (n+1) w hw
  · intro θ hθ
    exact walks_scalar_cauchy_all b f γ hp a ha k hk θ n

section ExplicitAngularPoles
open AddCircle
open UniformLanczos.Theorem516FrozenInverse20261205
local instance : Fact (0 < 2*Real.pi) := ⟨by linarith [Real.pi_pos]⟩

/-- Coefficients of the first angular jet in inverse powers of the
actual frozen denominator. P and Q are the two Fourier characters;
S=P+Q and T=P-Q. -/
def walksFirstA (c p P Q : ℂ) : ℂ :=
  c*(P+Q)*P-p*P^2

def walksFirstB (x p P Q : ℂ) : ℂ :=
  -p*x*(P+Q)*P*(P-Q)

/-- Four explicit weights of the full quadratic jet, in increasing
pole order 2,3,4,5. Here v is one half of the second derivative of
the leading bond. No spectral variable occurs in these weights. -/
def walksSecondW (x c p k q v P Q : ℂ) (n : ℕ) : ℂ :=
  let S := P+Q
  let T := P-Q
  let A := walksFirstA c p P Q
  let B := walksFirstB x p P Q
  let DA := -2*(c-p)*P^2
  let DB := p*x*P*(T^2+S*T+S^2)
  match n with
  | 0 => k*S*P+(v-q)*P^2
  | 1 => (c*S+p*Q)*A+p*S*DA+
      x*P*(-q*S*T+v*(-2*Q*T+S*(2*T+S)))
  | 2 => (c*S+p*Q)*B+p*S*(DB-2*x*T*A)+2*v*x^2*S*P*T^2
  | 3 => -3*p*x*S*T*B
  | _ => 0

theorem walks_eval_scalar_at (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (c : ℂ) (t : TCircle) :
    walksEval x z hz (.scalar c) t = c := rfl

theorem walks_eval_character_at (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (n : ℤ) (t : TCircle) :
    walksEval x z hz (.character n) t = fourier n t := rfl

theorem walks_eval_inverse_at (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (t : TCircle) :
    walksEval x z hz .inverseDen t = (circleDen x z t)⁻¹ := by
  change 1/circleDen x z t = _
  exact one_div _

theorem walks_eval_plus_at (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (g h : WalksAngularExpr) (t : TCircle) :
    walksEval x z hz (.plus g h) t =
      walksEval x z hz g t+walksEval x z hz h t := rfl

theorem walks_eval_times_at (x : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*x*Real.cos t:ℝ):ℂ))
    (g h : WalksAngularExpr) (t : TCircle) :
    walksEval x z hz (.times g h) t =
      walksEval x z hz g t*walksEval x z hz h t := rfl

/-- The first actual open angular jet has only poles 2 and 3. -/
theorem walks_first_poles (b : Profiles) (a : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*b 0 a*Real.cos t:ℝ):ℂ))
    (t : TCircle) :
    let x := (b 0 a:ℂ)
    let c := (b 1 a:ℂ)
    let p := ((deriv (b 0) a:ℝ):ℂ)
    let P := fourier 1 t
    let Q := fourier (-1) t
    let R := (circleDen (b 0 a) z t)⁻¹
    walksEval (b 0 a) z hz (walksAngularOne b a (-1)) t =
      walksFirstA c p P Q*R^2+walksFirstB x p P Q*R^3 := by
  dsimp only
  simp only [walksAngularOne,walksAngularZero,walksAngularBond,walksAngularShift,
    walksAngularWeighted,walksAngularQuadratic,walksAngularDeriv,
    walks_eval_scalar_at,walks_eval_character_at,walks_eval_inverse_at,
    walks_eval_plus_at,walks_eval_times_at,neg_neg,Int.cast_one,Int.cast_neg,
    one_mul,zero_mul,add_zero,Complex.ofReal_zero]
  unfold walksFirstA walksFirstB
  ring_nf <;> simp only [Complex.I_sq] <;> ring

set_option maxHeartbeats 20000000 in
/-- Exact second-jet pole expansion at every point of the actual
circle, before either the angular or contour integration. -/
theorem walks_second_poles (b : Profiles) (a : ℝ) (z : ℂ)
    (hz : ∀ t : ℝ, z ≠ ((2*b 0 a*Real.cos t:ℝ):ℂ))
    (t : TCircle) :
    let x := (b 0 a:ℂ)
    let c := (b 1 a:ℂ)
    let p := ((deriv (b 0) a:ℝ):ℂ)
    let k := (b 2 a:ℂ)
    let q := ((deriv (b 1) a:ℝ):ℂ)
    let v := ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ)
    let P := fourier 1 t
    let Q := fourier (-1) t
    let R := (circleDen (b 0 a) z t)⁻¹
    walksEval (b 0 a) z hz (walksAngularTwo b a (-1)) t =
      walksSecondW x c p k q v P Q 0*R^2+
      walksSecondW x c p k q v P Q 1*R^3+
      walksSecondW x c p k q v P Q 2*R^4+
      walksSecondW x c p k q v P Q 3*R^5 := by
  dsimp only
  simp only [walksAngularTwo,walksAngularOne,walksAngularZero,walksAngularBond,
    walksAngularShift,walksAngularWeighted,walksAngularQuadratic,walksAngularDeriv,
    walks_eval_scalar_at,walks_eval_character_at,walks_eval_inverse_at,
    walks_eval_plus_at,walks_eval_times_at,neg_neg,Int.cast_one,Int.cast_neg,
    one_mul,zero_mul,add_zero,Complex.ofReal_zero]
  simp only [walksSecondW,walksFirstA,walksFirstB]
  ring_nf <;> simp only [show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring,
    show Complex.I^4 = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num,
    Complex.I_sq]
  <;> ring

/-- Real-angle weights of the four poles; these are continuous on
the entire real line, independently of the frozen spectral variable. -/
def walksSecondWeight (b : Profiles) (a : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  walksSecondW (b 0 a:ℂ) (b 1 a:ℂ) ((deriv (b 0) a:ℝ):ℂ)
    (b 2 a:ℂ) ((deriv (b 1) a:ℝ):ℂ) ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ)
    (mode θ) (mode (-θ)) n

theorem walks_second_weight_continuous (b : Profiles) (a : ℝ) (n : ℕ) :
    Continuous (walksSecondWeight b a n) := by
  change Continuous (fun θ : ℝ => walksSecondWeight b a n θ)
  rcases n with _|n
  · unfold walksSecondWeight
    simp only [walksSecondW,walksFirstA,walksFirstB,mode]
    fun_prop
  rcases n with _|n
  · unfold walksSecondWeight
    simp only [walksSecondW,walksFirstA,walksFirstB,mode]
    fun_prop
  rcases n with _|n
  · unfold walksSecondWeight
    simp only [walksSecondW,walksFirstA,walksFirstB,mode]
    fun_prop
  rcases n with _|n
  · unfold walksSecondWeight
    simp only [walksSecondW,walksFirstA,walksFirstB,mode]
    fun_prop
  · change Continuous (fun _ : ℝ => (0:ℂ))
    exact continuous_const

/-- Convert the angular pointwise identity to the actual (0,-1)
resolvent entry. The four terms are honest Fourier integrals. -/
theorem walks_second_multiplier (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) :
    resolventJet b a z 2 0 (-1) =
      multiplierEntry (b 0 a) 2 (walksSecondWeight b a 0) z+
      multiplierEntry (b 0 a) 3 (walksSecondWeight b a 1) z+
      multiplierEntry (b 0 a) 4 (walksSecondWeight b a 2) z+
      multiplierEntry (b 0 a) 5 (walksSecondWeight b a 3) z := by
  let hs := frozen_domain_avoids_symbol (b 0 a) h0 z hz
  rw [walks_angular_two_actual b a h0 h1 z hz,walks_circle_interval]
  have hi (n : ℕ) : IntervalIntegrable
      (fun θ : ℝ => walksSecondWeight b a n θ/(z-symbol (b 0 a) θ)^(n+2))
      volume (-Real.pi) Real.pi := by
    have hsym : Continuous (symbol (b 0 a)) := by unfold symbol; fun_prop
    apply Continuous.intervalIntegrable
    exact (walks_second_weight_continuous b a n).div
      ((continuous_const.sub hsym).pow (n+2))
      (fun θ => pow_ne_zero _ (sub_ne_zero.mpr (hs θ)))
  have he : (∫ θ in (-Real.pi)..Real.pi,
      fourier (0:ℤ) (θ:TCircle) *
        walksEval (b 0 a) z hs (walksAngularTwo b a (-1)) (θ:TCircle)) =
      ∫ θ in (-Real.pi)..Real.pi,
        walksSecondWeight b a 0 θ/(z-symbol (b 0 a) θ)^2+
        walksSecondWeight b a 1 θ/(z-symbol (b 0 a) θ)^3+
        walksSecondWeight b a 2 θ/(z-symbol (b 0 a) θ)^4+
        walksSecondWeight b a 3 θ/(z-symbol (b 0 a) θ)^5 := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [walks_second_poles b a z hs (θ:TCircle)]
    simp only [mode_at_real,circle_den_at_real,Int.cast_zero,zero_mul,
      Complex.exp_zero,one_mul,Int.cast_one,Int.cast_neg,neg_mul,
      walksSecondWeight,mode,symbol,Complex.ofReal_neg]
    simp only [div_eq_mul_inv,inv_pow]
    <;> ring
  rw [he]
  rw [intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
    intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
    intervalIntegral.integral_add (hi 0) (hi 1)]
  unfold multiplierEntry
  ring

end ExplicitAngularPoles

/-- Integrability of the actual outer contour multiplier, obtained
directly from the already certified product majorant and Fubini.
In particular, no continuity assumption on the integral is added. -/
theorem walks_multiplier_outer_integrable (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (k : ℕ) (hk : k < 3) (p : ℕ)
    (w : ℝ → ℂ) (hw : Continuous w) :
    IntervalIntegrable (fun t => contourNorm*
      (f k (γ a t)*multiplierEntry (b 0 a) p w (γ a t)*deriv (γ a) t))
      volume 0 1 := by
  let F : ℝ → ℝ → ℂ := fun t θ =>
    (contourNorm*f k (γ a t)*deriv (γ a) t)*
      (fourierNorm*(w θ/(γ a t-symbol (b 0 a) θ)^p))
  have ht : (0:ℝ) ≤ 1 := by norm_num
  have hθ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpF : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    simpa only [F,uIoc_of_le ht,uIoc_of_le hθ] using
      walks_cauchy_product_integrable b f γ hp a ha k hk p w hw
  have hrow (t : ℝ) :
      (∫ θ, F t θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi))) =
        contourNorm*(f k (γ a t)*multiplierEntry (b 0 a) p w (γ a t)*deriv (γ a) t) := by
    rw [← intervalIntegral.integral_of_le hθ]
    unfold F multiplierEntry
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  have hi := hpF.integral_prod_left
  simp_rw [Function.uncurry,hrow] at hi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi

/-- The four higher-pole responses of the actual holomorphic weight.
These are the evaluated contour contributions, not a formal
application of a derivative to the monomial moments. -/
def walksAngularResponse (b : Profiles) (B : Profiles) (f : ℕ → ℂ → ℂ)
    (a : ℝ) (k n : ℕ) : ℂ :=
  fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
    walksSecondWeight B a n θ *
      (iteratedDeriv (n+1) (f k) (symbol (b 0 a) θ)/((n+1).factorial:ℂ))

/-- Complete evaluation of the contour of the actual second
resolvent jet as four angular differential integrals. B may be the
profile with its top coefficient deleted. -/
theorem walks_second_contour_poles (b B : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) (hbase : B 0 a = b 0 a) (k : ℕ) (hk : k < 3) :
    contourApply (f k) (γ a) (fun z => resolventJet B a z 2 0 (-1)) =
      walksAngularResponse b B f a k 0+walksAngularResponse b B f a k 1+
      walksAngularResponse b B f a k 2+walksAngularResponse b B f a k 3 := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  let M : ℕ → ℂ → ℂ := fun n => multiplierEntry (b 0 a) (n+2)
    (walksSecondWeight B a n)
  let G : ℕ → ℝ → ℂ := fun n t =>
    contourNorm*(f k (γ a t)*M n (γ a t)*deriv (γ a) t)
  have hi (n : ℕ) : IntervalIntegrable (G n) volume 0 1 :=
    walks_multiplier_outer_integrable b f γ hp a ha k hk (n+2)
      (walksSecondWeight B a n) (walks_second_weight_continuous B a n)
  have he (n : ℕ) : (∫ t in (0:ℝ)..1, G n t) =
      walksAngularResponse b B f a k n := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    change contourApply (f k) (γ a) (M n) = _
    unfold M walksAngularResponse
    exact walks_multiplier_cauchy_all b f γ hp a ha k hk (n+1)
      (walksSecondWeight B a n) (walks_second_weight_continuous B a n)
  have hjet (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      resolventJet B a (γ a t) 2 0 (-1) =
        M 0 (γ a t)+M 1 (γ a t)+M 2 (γ a t)+M 3 (γ a t) := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hz : γ a t ∈ frozenDomain (B 0 a) := by
      rw [hbase]
      intro hz
      obtain ⟨y,hy,he⟩ := hz
      exact (hpath t ht').2 y hy he.symm
    have h := walks_second_multiplier B a (by rw [hbase]; exact hb.le)
      (by rw [hbase]; linarith) (γ a t) hz
    rw [hbase] at h
    exact h
  calc
    _ = ∫ t in (0:ℝ)..1, G 0 t+G 1 t+G 2 t+G 3 t := by
      unfold contourApply
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      change contourNorm*(f k (γ a t)*resolventJet B a (γ a t) 2 0 (-1)*
        deriv (γ a) t) = _
      rw [hjet t ht]
      dsimp only [G]
      ring
    _ = (∫ t in (0:ℝ)..1, G 0 t)+(∫ t in (0:ℝ)..1, G 1 t)+
        (∫ t in (0:ℝ)..1, G 2 t)+(∫ t in (0:ℝ)..1, G 3 t) := by
      rw [intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
        intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
        intervalIntegral.integral_add (hi 0) (hi 1)]
    _ = _ := by rw [he 0,he 1,he 2,he 3]

/-- Direct specialization to the top-removed profile used in
Theorem 5.16, leaving no uncomputed resolvent in the second contour. -/
theorem walks_second_top_removed_poles (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3) (a : ℝ)
    (ha : 0 < a) :
    contourApply (f 0) (γ a)
      (fun z => resolventJet (withoutTop b 2) a z 2 0 (-1)) =
      walksAngularResponse b (withoutTop b 2) f a 0 0+
      walksAngularResponse b (withoutTop b 2) f a 0 1+
      walksAngularResponse b (withoutTop b 2) f a 0 2+
      walksAngularResponse b (withoutTop b 2) f a 0 3 :=
  walks_second_contour_poles b (withoutTop b 2) f γ hp a ha
    (by simp [withoutTop]) 0 (by omega)

/-- The angular integration-by-parts density. For u=2 cos θ,
it is the derivative of 2 sin θ times h(u) f(xu). Its two arguments
F and DF are successive derivatives of the same weight at xu. -/
def walksAngularIBP (x u h dh F DF : ℂ) : ℂ :=
  (u*h+(u^2-4)*dh)*F+x*(u^2-4)*h*DF

/-- The first spatial moment has zero integral: its whole even
angular density is a single exact angular derivative. -/
theorem walks_first_spatial_ibp (x u F1 F2 : ℂ) :
    -(u^2-2)/2*F1-x*u*(u^2-4)/4*F2 =
      walksAngularIBP x u (-u/4) (-1/4) F1 F2 := by
  unfold walksAngularIBP
  ring

/-- Exact certificate for the single quadratic spatial insertion.
The remaining density is the (E²-1) contribution with the literal
factor 1/6 for v=b₀''/2. -/
theorem walks_single_spatial_ibp (x u F0 F1 F2 F3 : ℂ) :
    x*((u^2-2)/2*F1+x*(3*u^3/4-2*u)*F2+
      x^2*u^2*(u^2-4)/6*F3) -
      (x^2*u^3*F2+x*u^2*F1-u*F0)/12 =
    walksAngularIBP x u (x^2*u^2/6) (x^2*u/3) F2 F3+
    walksAngularIBP x u (x*u/6) (x/6) F1 F2+
    walksAngularIBP x u (1/12) 0 F0 F1 := by
  unfold walksAngularIBP
  ring

/-- The mixed affine-spatial terms in the second Freud coefficient,
including the exterior first-order factor, are exact derivatives. -/
theorem walks_mixed_spatial_ibp (x u F1 F2 F3 : ℂ) :
    -(x^2*u^2*(u^2-4)/4)*F3+
      x*(3*u-u^3)*F2-(u^2-2)/2*F1 =
    walksAngularIBP x u (-x*u^2/4) (-x*u/2) F2 F3+
    walksAngularIBP x u (-u/4) (-1/4) F1 F2 := by
  unfold walksAngularIBP
  ring

/-- Exact certificate for the double spatial insertion. The residual
is (E³-E²-E+1) with the manuscript's factor 1/(24x), including
the factor u/2 from the first Fourier mode. -/
theorem walks_double_spatial_ibp (x u F0 F1 F2 F3 F4 : ℂ)
    (hx : x ≠ 0) :
    x*(u^3-5*u/2)/2*F2+
      x^2*(5*u^4/2-8*u^2)/6*F3+
      x^3*u^3*(u^2-4)/16*F4 -
      (x^2*u^4*F3+2*x*u^3*F2-u^2*F1+u*F0/x)/48 =
    walksAngularIBP x u (x^2*u^3/16) (3*x^2*u^2/16) F3 F4+
    walksAngularIBP x u (7*x*u^2/48) (7*x*u/24) F2 F3+
    walksAngularIBP x u (u/48) (1/48) F1 F2+
    walksAngularIBP x u (-1/(48*x)) 0 F0 F1 := by
  unfold walksAngularIBP
  field_simp [hx]
  <;> ring

/-- The constant double insertion and the outer affine factor
combine to the second derivative of x times the frozen response. -/
theorem walks_constant_mass_ibp (x u F1 F2 : ℂ) :
    x*u^3/4*F2+u^2/2*F1 =
      (2*u^2*F1+x*u^3*F2)/4 := by ring

/-- The classical fundamental theorem applied to the specific
angular primitive used by the spatial insertions. The endpoints
vanish at ±π. It is not necessary to introduce an approximation
of the holomorphic weight by polynomial test functions. -/
theorem walks_angular_primitive_zero (G DG : ℝ → ℂ)
    (hG : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt G (DG θ) θ)
    (hGc : ContinuousOn G (uIcc (-Real.pi) Real.pi))
    (hDGc : ContinuousOn DG (uIcc (-Real.pi) Real.pi)) :
    (∫ θ in (-Real.pi)..Real.pi,
      ((2*Real.cos θ:ℝ):ℂ)*G θ+
        ((2*Real.sin θ:ℝ):ℂ)*DG θ) = 0 := by
  have hD (θ : ℝ) (hθ : θ ∈ uIcc (-Real.pi) Real.pi) :
      HasDerivAt (fun t : ℝ => ((2*Real.sin t:ℝ):ℂ)*G t)
        (((2*Real.cos θ:ℝ):ℂ)*G θ+
          ((2*Real.sin θ:ℝ):ℂ)*DG θ) θ := by
    have hsinR := (Real.hasDerivAt_sin θ).const_mul (2:ℝ)
    have hcast : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 (2*Real.sin θ) := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=2*Real.sin θ)).hasDerivAt
    have hs : HasDerivAt (fun t : ℝ => ((2*Real.sin t:ℝ):ℂ))
        ((2*Real.cos θ:ℝ):ℂ) θ := by
      simpa only [Function.comp_def,Complex.real_smul,smul_eq_mul,mul_one] using
        hcast.scomp θ hsinR
    exact hs.mul (hG θ hθ)
  have hi : IntervalIntegrable
      (fun θ => ((2*Real.cos θ:ℝ):ℂ)*G θ+
        ((2*Real.sin θ:ℝ):ℂ)*DG θ) volume (-Real.pi) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    have hc : Continuous (fun θ : ℝ => ((2*Real.cos θ:ℝ):ℂ)) := by fun_prop
    have hs : Continuous (fun θ : ℝ => ((2*Real.sin θ:ℝ):ℂ)) := by fun_prop
    exact (hc.continuousOn.mul hGc).add (hs.continuousOn.mul hDGc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi]
  simp [Real.sin_pi,Real.sin_neg]

/-- Symmetric polynomial form of the four actual angular weights.
The auxiliary w=P Q is retained until the character relation w=1
is applied; this makes the algebraic identity unconditional. -/
def walksSecondEvenW (x c p k q v u w : ℂ) (n : ℕ) : ℂ :=
  match n with
  | 0 => k*u^2/2+(v-q)*(u^2-2*w)/2
  | 1 => c^2*u^3/2+c*p*u*(4*w-3*u^2/2)+p^2*(u^3-5*w*u/2)+
      x*(-q*u*(u^2-4*w)/2+v*(3*u^3/2-4*w*u))
  | 2 => -3*c*p*x*u^2*(u^2-4*w)/2+
      p^2*x*(5*u^4/2-8*w*u^2)+v*x^2*u^2*(u^2-4*w)
  | 3 => 3*p^2*x^2*u^3*(u^2-4*w)/2
  | _ => 0

theorem walks_second_even_algebra (x c p k q v P Q : ℂ) (n : ℕ) :
    (walksSecondW x c p k q v P Q n+
      walksSecondW x c p k q v Q P n)/2 =
      walksSecondEvenW x c p k q v (P+Q) (P*Q) n := by
  rcases n with _|n
  · simp only [walksSecondW,walksSecondEvenW,walksFirstA,walksFirstB]; ring
  rcases n with _|n
  · simp only [walksSecondW,walksSecondEvenW,walksFirstA,walksFirstB]; ring
  rcases n with _|n
  · simp only [walksSecondW,walksSecondEvenW,walksFirstA,walksFirstB]; ring
  rcases n with _|n
  · simp only [walksSecondW,walksSecondEvenW,walksFirstA,walksFirstB]; ring
  · simp [walksSecondW,walksSecondEvenW]

/-- The two Fourier characters are reciprocals. -/
theorem walks_mode_pair (θ : ℝ) : mode θ*mode (-θ) = 1 := by
  unfold mode
  rw [← Complex.exp_add]
  rw [show (θ:ℂ)*Complex.I+((-θ:ℝ):ℂ)*Complex.I = 0 by push_cast; ring]
  exact Complex.exp_zero

theorem walks_mode_sum (θ : ℝ) :
    mode θ+mode (-θ) = ((2*Real.cos θ:ℝ):ℂ) := by
  unfold mode
  rw [Complex.exp_mul_I,Complex.exp_mul_I]
  simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos]
  push_cast
  ring

/-- The actual second contour can be averaged over opposite angles
without requiring the holomorphic derivatives to be real-valued. -/
def walksEvenSecondWeight (b : Profiles) (a : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  walksSecondEvenW (b 0 a:ℂ) (b 1 a:ℂ) ((deriv (b 0) a:ℝ):ℂ)
    (b 2 a:ℂ) ((deriv (b 1) a:ℝ):ℂ) ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ)
    ((2*Real.cos θ:ℝ):ℂ) 1 n

theorem walks_second_weight_even (b : Profiles) (a : ℝ) (n : ℕ) (θ : ℝ) :
    (walksSecondWeight b a n θ+walksSecondWeight b a n (-θ))/2 =
      walksEvenSecondWeight b a n θ := by
  unfold walksSecondWeight walksEvenSecondWeight
  rw [neg_neg,walks_second_even_algebra,walks_mode_pair,walks_mode_sum]

/-- All holomorphic derivatives on the actual open neighborhood
exist and are continuous there. This uses Mathlib's existing
holomorphic differentiation theorem. -/
theorem walks_iterated_diff (U : Set ℂ) (hU : IsOpen U)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n g) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

theorem walks_angular_derivative_continuous (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) (n : ℕ) :
    Continuous (fun θ : ℝ => iteratedDeriv n (f k) (symbol (b 0 a) θ)) := by
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hs : Continuous (symbol (b 0 a)) := by unfold symbol; fun_prop
  have hd := walks_iterated_diff U hU (f k) (hf k hk).differentiableOn n
  apply continuous_iff_continuousAt.mpr
  intro θ
  have hm : symbol (b 0 a) θ ∈ U :=
    hband _ (walks_symbol_band b f γ hp a θ ha).1
  exact (hd.continuousOn.continuousAt (hU.mem_nhds hm)).comp
    (hs.continuousAt : ContinuousAt (symbol (b 0 a)) θ)

/-- Replace the actual four-pole response by its even polynomial
density, with the original factorial normalization intact. -/
theorem walks_angular_response_even (b B : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) (n : ℕ) :
    walksAngularResponse b B f a k n =
      fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
        walksEvenSecondWeight B a n θ *
          (iteratedDeriv (n+1) (f k) (symbol (b 0 a) θ)/((n+1).factorial:ℂ)) := by
  let F : ℝ → ℂ := fun θ =>
    iteratedDeriv (n+1) (f k) (symbol (b 0 a) θ)/((n+1).factorial:ℂ)
  let G : ℝ → ℂ := fun θ => walksSecondWeight B a n θ*F θ
  have hF : Continuous F :=
    (walks_angular_derivative_continuous b f γ hp a ha k hk (n+1)).div_const _
  have hG : Continuous G := (walks_second_weight_continuous B a n).mul hF
  have hneg (θ : ℝ) : F (-θ)=F θ := by simp [F,symbol,Real.cos_neg]
  have hi : IntervalIntegrable G volume (-Real.pi) Real.pi :=
    hG.intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun θ : ℝ => G (-θ)) volume (-Real.pi) Real.pi :=
    (hG.comp continuous_neg).intervalIntegrable _ _
  have he : (∫ θ in (-Real.pi)..Real.pi, G (-θ)) =
      ∫ θ in (-Real.pi)..Real.pi, G θ := by
    simpa only [neg_neg] using
      intervalIntegral.integral_comp_neg G (a:=(-Real.pi)) (b:=Real.pi)
  have havg : (∫ θ in (-Real.pi)..Real.pi,
      (1/2:ℂ)*(G θ+G (-θ))) = ∫ θ in (-Real.pi)..Real.pi, G θ := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hi',he]
    ring
  unfold walksAngularResponse
  change fourierNorm*(∫ θ in (-Real.pi)..Real.pi, G θ) =
    fourierNorm*(∫ θ in (-Real.pi)..Real.pi, walksEvenSecondWeight B a n θ*F θ)
  rw [← havg]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only [G]
  rw [hneg θ,← walks_second_weight_even B a n θ]
  ring

/-- The density used in the explicit algebraic reductions is the
actual derivative of a periodic angular primitive. Here h is any
entire multiplier, and g is the actual holomorphic weight (or one
of its derivatives) on the given neighborhood of the band. -/
theorem walks_ibp_integral_zero (U : Set ℂ) (hU : IsOpen U)
    (x : ℝ) (g h : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hh : Differentiable ℂ h) (hmem : ∀ θ : ℝ, symbol x θ ∈ U) :
    (∫ θ in (-Real.pi)..Real.pi,
      walksAngularIBP (x:ℂ) ((2*Real.cos θ:ℝ):ℂ)
        (h ((2*Real.cos θ:ℝ):ℂ)) (deriv h ((2*Real.cos θ:ℝ):ℂ))
        (g (symbol x θ)) (deriv g (symbol x θ))) = 0 := by
  let u : ℝ → ℂ := fun θ => ((2*Real.cos θ:ℝ):ℂ)
  let v : ℝ → ℂ := fun θ => ((2*Real.sin θ:ℝ):ℂ)
  let G : ℝ → ℂ := fun θ => h (u θ)*g (symbol x θ)
  let DG : ℝ → ℂ := fun θ =>
    -v θ*(deriv h (u θ)*g (symbol x θ)+(x:ℂ)*h (u θ)*deriv g (symbol x θ))
  have hu (θ : ℝ) : HasDerivAt u (-v θ) θ := by
    have hcos := (Real.hasDerivAt_cos θ).const_mul (2:ℝ)
    have hcast : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 (2*Real.cos θ) := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=2*Real.cos θ)).hasDerivAt
    simpa only [u,v,Function.comp_def,Complex.real_smul,smul_eq_mul,mul_one,
      mul_neg,Complex.ofReal_neg] using hcast.scomp θ hcos
  have hsym (θ : ℝ) : HasDerivAt (symbol x) (-(x:ℂ)*v θ) θ := by
    have he : symbol x = fun t => (x:ℂ)*u t := by
      funext t
      unfold symbol u
      push_cast
      ring
    rw [he]
    simpa only [mul_neg,neg_mul] using (hu θ).const_mul (x:ℂ)
  have hG (θ : ℝ) : HasDerivAt G (DG θ) θ := by
    have h1 := (hh (u θ)).hasDerivAt.scomp θ (hu θ)
    have h2 := (hg.differentiableAt (hU.mem_nhds (hmem θ))).hasDerivAt.scomp
      θ (hsym θ)
    have hprod := h1.mul h2
    change HasDerivAt G
      ((-v θ • deriv h (u θ))*g (symbol x θ)+
        h (u θ)*((-(x:ℂ)*v θ) • deriv g (symbol x θ))) θ at hprod
    have he :
        (-v θ • deriv h (u θ))*g (symbol x θ)+
          h (u θ)*((-(x:ℂ)*v θ) • deriv g (symbol x θ)) = DG θ := by
      simp only [smul_eq_mul,DG]
      ring
    rw [he] at hprod
    exact hprod
  have huc : Continuous u := by unfold u; fun_prop
  have hvc : Continuous v := by unfold v; fun_prop
  have hsc : Continuous (symbol x) := by unfold symbol; fun_prop
  have hgc : Continuous (fun θ => g (symbol x θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hg.continuousOn.continuousAt (hU.mem_nhds (hmem θ))).comp
      (hsc.continuousAt : ContinuousAt (symbol x) θ)
  have hgdc : Continuous (fun θ => deriv g (symbol x θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact ((hg.deriv hU).continuousOn.continuousAt (hU.mem_nhds (hmem θ))).comp
      (hsc.continuousAt : ContinuousAt (symbol x) θ)
  have hhd : Continuous (deriv h) := by
    exact continuousOn_univ.mp (hh.differentiableOn.deriv isOpen_univ).continuousOn
  have hGc : Continuous G := (hh.continuous.comp huc).mul hgc
  have hDGc : Continuous DG :=
    hvc.neg.mul (((hhd.comp huc).mul hgc).add
      ((continuous_const.mul (hh.continuous.comp huc)).mul hgdc))
  have hz := walks_angular_primitive_zero G DG (fun θ _ => hG θ)
    hGc.continuousOn hDGc.continuousOn
  have he : (∫ θ in (-Real.pi)..Real.pi, u θ*G θ+v θ*DG θ) =
      ∫ θ in (-Real.pi)..Real.pi,
        walksAngularIBP (x:ℂ) (u θ) (h (u θ)) (deriv h (u θ))
          (g (symbol x θ)) (deriv g (symbol x θ)) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    have htrig : -(v θ)^2 = (u θ)^2-4 := by
      have ht := congrArg (fun t : ℝ => (t:ℂ)) (Real.sin_sq_add_cos_sq θ)
      push_cast at ht
      dsimp only [v,u]
      push_cast
      linear_combination -4*ht
    calc
      _ = u θ*h (u θ)*g (symbol x θ) +
        (-(v θ)^2)*(deriv h (u θ)*g (symbol x θ)+
          (x:ℂ)*h (u θ)*deriv g (symbol x θ)) := by
            dsimp only [G,DG]
            ring
      _ = _ := by rw [htrig]; unfold walksAngularIBP; ring
  rw [← he]
  exact hz

/-- Apply the primitive identity to any of the actual canonical
holomorphic derivatives, rather than to monomial test functions. -/
theorem walks_ibp_canonical_zero (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3)
    (n : ℕ) (h : ℂ → ℂ) (hh : Differentiable ℂ h) :
    (∫ θ in (-Real.pi)..Real.pi,
      walksAngularIBP (b 0 a:ℂ) ((2*Real.cos θ:ℝ):ℂ)
        (h ((2*Real.cos θ:ℝ):ℂ)) (deriv h ((2*Real.cos θ:ℝ):ℂ))
        (iteratedDeriv n (f k) (symbol (b 0 a) θ))
        (iteratedDeriv (n+1) (f k) (symbol (b 0 a) θ))) = 0 := by
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have hmem (θ : ℝ) : symbol (b 0 a) θ ∈ U :=
    hband _ (walks_symbol_band b f γ hp a θ ha).1
  have hd := walks_iterated_diff U hU (f k) (hf k hk).differentiableOn n
  rw [iteratedDeriv_succ]
  exact walks_ibp_integral_zero U hU (b 0 a) (iteratedDeriv n (f k)) h hd hh hmem

/-- Normalized angular moments of the genuine holomorphic
derivatives, with u=2 cos θ. -/
def walksMoment (x : ℝ) (g : ℂ → ℂ) (n m : ℕ) : ℂ :=
  fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
    ((2*Real.cos θ:ℝ):ℂ)^m*iteratedDeriv n g (symbol x θ)

/-- The angular primitive gives a finite linear recurrence between
actual derivative moments. No convergence of a formal power series
is involved. -/
def walksMomentIBP (x : ℂ) (M : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  ((m:ℂ)+1)*M n (m+1)-4*(m:ℂ)*M n (m-1)+
    x*(M (n+1) (m+2)-4*M (n+1) m)

theorem walks_moment_ibp (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) (n m : ℕ) :
    walksMomentIBP (b 0 a:ℂ) (walksMoment (b 0 a) (f k)) n m = 0 := by
  let x := (b 0 a:ℂ)
  let u : ℝ → ℂ := fun θ => ((2*Real.cos θ:ℝ):ℂ)
  let F : ℕ → ℝ → ℂ := fun j θ => iteratedDeriv j (f k) (symbol (b 0 a) θ)
  let G : ℕ → ℕ → ℝ → ℂ := fun j l θ => u θ^l*F j θ
  have hu : Continuous u := by unfold u; fun_prop
  have hi (j l : ℕ) : IntervalIntegrable (G j l) volume (-Real.pi) Real.pi :=
    ((hu.pow l).mul (walks_angular_derivative_continuous b f γ hp a ha k hk j)).intervalIntegrable _ _
  have hh : Differentiable ℂ (fun z : ℂ => z^m) := differentiable_id.pow m
  have hz := walks_ibp_canonical_zero b f γ hp a ha k hk n (fun z : ℂ => z^m) hh
  have hd (z : ℂ) : deriv (fun z : ℂ => z^m) z = (m:ℂ)*z^(m-1) := by
    simpa only [id_eq,one_mul,mul_one] using ((hasDerivAt_id z).fun_pow m).deriv
  have he : (∫ θ in (-Real.pi)..Real.pi,
      walksAngularIBP x (u θ) ((u θ)^m) (deriv (fun z : ℂ => z^m) (u θ))
        (F n θ) (F (n+1) θ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        (((m:ℂ)+1)*G n (m+1) θ-4*(m:ℂ)*G n (m-1) θ)+
          (x*G (n+1) (m+2) θ-(4*x)*G (n+1) m θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only [G]
    rw [hd]
    unfold walksAngularIBP
    cases m with
    | zero => simp; ring
    | succ m =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
      ring
  change (∫ θ in (-Real.pi)..Real.pi,
      walksAngularIBP x (u θ) ((u θ)^m) (deriv (fun z : ℂ => z^m) (u θ))
        (F n θ) (F (n+1) θ)) = 0 at hz
  rw [he,intervalIntegral.integral_add
    (((hi n (m+1)).const_mul _).sub ((hi n (m-1)).const_mul _))
    (((hi (n+1) (m+2)).const_mul _).sub ((hi (n+1) m).const_mul _)),
    intervalIntegral.integral_sub ((hi n (m+1)).const_mul _) ((hi n (m-1)).const_mul _),
    intervalIntegral.integral_sub ((hi (n+1) (m+2)).const_mul _) ((hi (n+1) m).const_mul _)] at hz
  simp only [intervalIntegral.integral_const_mul] at hz
  unfold walksMomentIBP walksMoment
  change ((m:ℂ)+1)*(fourierNorm*∫ θ in (-Real.pi)..Real.pi, G n (m+1) θ)-
    4*(m:ℂ)*(fourierNorm*∫ θ in (-Real.pi)..Real.pi, G n (m-1) θ)+
    x*((fourierNorm*∫ θ in (-Real.pi)..Real.pi, G (n+1) (m+2) θ)-
      4*(fourierNorm*∫ θ in (-Real.pi)..Real.pi, G (n+1) m θ)) = 0
  linear_combination fourierNorm*hz

/-- Literal four-pole second Freud mass, after angle reflection and
including the exterior b₁ factor. The top coefficient b₂ is zero. -/
def walksSecondMomentMass (x c p q v : ℂ) (M : ℕ → ℕ → ℂ) : ℂ :=
  x*((v-q)*(M 1 2-2*M 1 0)/2+
    (c^2*M 2 3/2+c*p*(4*M 2 1-3*M 2 3/2)+
      p^2*(M 2 3-5*M 2 1/2)+
      x*(-q*(M 2 3-4*M 2 1)/2+v*(3*M 2 3/2-4*M 2 1)))/2+
    (-3*c*p*x*(M 3 4-4*M 3 2)/2+
      p^2*x*(5*M 3 4/2-8*M 3 2)+
      v*x^2*(M 3 4-4*M 3 2))/6+
    (3*p^2*x^2*(M 4 5-4*M 4 3)/2)/24)+c^2*M 1 2/2

/-- The exact target differential mass, with the three Euler
operators already expanded by the chain rule at the integrand. -/
def walksSecondEulerMass (x c p v : ℂ) (M : ℕ → ℕ → ℂ) : ℂ :=
  c^2*(M 1 2/2+x*M 2 3/4)+
    v*(x^2*M 2 3+x*M 1 2-M 0 1)/12+
    p^2*(x^2*M 3 4+2*x*M 2 3-M 1 2+M 0 1/x)/48

/-- This is the entire second-order spatial cancellation in one
finite identity, using only four actual angular moment recurrences.
In particular, both the mixed c p and b₁' terms disappear. -/
theorem walks_second_moment_reduction (x c p q v : ℂ)
    (hx : x ≠ 0) (M : ℕ → ℕ → ℂ)
    (h00 : walksMomentIBP x M 0 0 = 0)
    (h11 : walksMomentIBP x M 1 1 = 0)
    (h22 : walksMomentIBP x M 2 2 = 0)
    (h33 : walksMomentIBP x M 3 3 = 0) :
    walksSecondMomentMass x c p q v M = walksSecondEulerMass x c p v M := by
  norm_num [walksMomentIBP] at h00 h11 h22 h33
  unfold walksSecondMomentMass walksSecondEulerMass
  linear_combination (norm := skip)
    (v/12-p^2/(48*x))*h00+
    (-x*q/4+v*x/6+p^2/48)*h11+
    (-c*p*x/4+v*x^2/6+7*p^2*x/48)*h22+
    (p^2*x^2/16)*h33
  field_simp [hx]
  <;> ring

/-- The reduction is instantiated on the actual holomorphic profile,
not on abstract moments satisfying unproved hypotheses. -/
theorem walks_second_actual_moment_reduction (b : Profiles)
    (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (hp : ProfileConditions b f γ 3) (a : ℝ) (ha : 0 < a) :
    let x := (b 0 a:ℂ)
    let c := (b 1 a:ℂ)
    let p := ((deriv (b 0) a:ℝ):ℂ)
    let q := ((deriv (b 1) a:ℝ):ℂ)
    let v := ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ)
    let M := walksMoment (b 0 a) (f 0)
    walksSecondMomentMass x c p q v M = walksSecondEulerMass x c p v M := by
  dsimp only
  apply walks_second_moment_reduction
  · exact Complex.ofReal_ne_zero.mpr (walks_actual_band b f γ hp a ha).1.ne'
  · exact walks_moment_ibp b f γ hp a ha 0 (by omega) 0 0
  · exact walks_moment_ibp b f γ hp a ha 0 (by omega) 1 1
  · exact walks_moment_ibp b f γ hp a ha 0 (by omega) 2 2
  · exact walks_moment_ibp b f γ hp a ha 0 (by omega) 3 3

/-- The first full contour is affine in the first bond profile,
with the coefficient given by the second angular moment. -/
theorem walks_first_contour_moment (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3) :
    contourApply (f k) (γ a) (fun z => resolventJet b a z 1 0 (-1)) =
      (b 1 a:ℂ)*walksMoment (b 0 a) (f k) 1 2/2 := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  obtain ⟨U,hU,hconv,hband,hf,hcd,hcont,hclose,hpath,hindex⟩ :=
    hp.2.2.2.1 a ha
  have he : contourApply (f k) (γ a) (fun z => resolventJet b a z 1 0 (-1)) =
      (b 1 a:ℂ)*contourApply (f k) (γ a) (fun z => shiftResponse (b 0 a) z 0 (-1)) := by
    unfold contourApply
    rw [← mul_assoc, mul_comm (b 1 a:ℂ) contourNorm, mul_assoc]
    apply congrArg (fun w : ℂ => contourNorm*w)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] using ht
    have hz : γ a t ∈ frozenDomain (b 0 a) := by
      intro hz
      obtain ⟨y,hy,he⟩ := hz
      exact (hpath t ht').2 y hy he.symm
    dsimp only
    rw [walks_first_jet_affine b a hb.le (by linarith) (γ a t) hz]
    ring
  rw [he,walks_shift_cauchy b f γ hp a ha k hk]
  let u : ℝ → ℂ := fun θ => ((2*Real.cos θ:ℝ):ℂ)
  let F : ℝ → ℂ := fun θ => deriv (f k) (symbol (b 0 a) θ)
  let G : ℝ → ℂ := fun θ => (mode θ*u θ)*F θ
  have hF : Continuous F := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
      walks_angular_derivative_continuous b f γ hp a ha k hk 1
  have hu : Continuous u := by unfold u; fun_prop
  have hm : Continuous mode := by unfold mode; fun_prop
  have hG : Continuous G := (hm.mul hu).mul hF
  have hneg : (∫ θ in (-Real.pi)..Real.pi, G (-θ)) =
      ∫ θ in (-Real.pi)..Real.pi, G θ := by
    simpa only [neg_neg] using
      intervalIntegral.integral_comp_neg G (a:=(-Real.pi)) (b:=Real.pi)
  have havg : (∫ θ in (-Real.pi)..Real.pi, G θ+G (-θ)) =
      2*(∫ θ in (-Real.pi)..Real.pi, G θ) := by
    have hi' : IntervalIntegrable (fun θ : ℝ => G (-θ)) volume (-Real.pi) Real.pi :=
      (hG.comp continuous_neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hG.intervalIntegrable _ _) hi',hneg]
    ring
  have hsum : (∫ θ in (-Real.pi)..Real.pi, G θ+G (-θ)) =
      ∫ θ in (-Real.pi)..Real.pi, u θ^2*F θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only [G,F,u]
    simp only [symbol,Real.cos_neg]
    have h := walks_mode_sum θ
    linear_combination (norm := ring) (((2*Real.cos θ:ℝ):ℂ)*
      deriv (f k) ((2*b 0 a*Real.cos θ:ℝ):ℂ))*h
  rw [hsum] at havg
  unfold walksMoment
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  change (b 1 a:ℂ)*(fourierNorm*∫ θ in (-Real.pi)..Real.pi, G θ) =
    (b 1 a:ℂ)*(fourierNorm*∫ θ in (-Real.pi)..Real.pi, u θ^2*F θ)/2
  rw [havg]
  ring

/-- A finite sum of explicit angular weights is a linear
combination of the actual moments. This helper retains each
factorial in the coefficient of its corresponding pole. -/
def walksMomentLinear (x : ℝ) (g : ℂ → ℂ) (n : ℕ)
    (C : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ range N, C m*walksMoment x g n m

theorem walks_moment_linear_integral (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k : ℕ) (hk : k < 3)
    (n : ℕ) (C : ℕ → ℂ) (N : ℕ) :
    (fourierNorm * ∫ θ in (-Real.pi)..Real.pi,
      (∑ m ∈ range N, C m*((2*Real.cos θ:ℝ):ℂ)^m)*
        iteratedDeriv n (f k) (symbol (b 0 a) θ)) =
      walksMomentLinear (b 0 a) (f k) n C N := by
  let u : ℝ → ℂ := fun θ => ((2*Real.cos θ:ℝ):ℂ)
  let F : ℝ → ℂ := fun θ => iteratedDeriv n (f k) (symbol (b 0 a) θ)
  have hu : Continuous u := by unfold u; fun_prop
  have hF : Continuous F :=
    walks_angular_derivative_continuous b f γ hp a ha k hk n
  have hi (m : ℕ) : IntervalIntegrable (fun θ => C m*(u θ^m*F θ))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((hu.pow m).mul hF)).intervalIntegrable _ _
  have he : (∫ θ in (-Real.pi)..Real.pi,
      (∑ m ∈ range N, C m*u θ^m)*F θ) =
      ∫ θ in (-Real.pi)..Real.pi, ∑ m ∈ range N, C m*(u θ^m*F θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    dsimp only
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  change fourierNorm*(∫ θ in (-Real.pi)..Real.pi,
    (∑ m ∈ range N, C m*u θ^m)*F θ) = _
  rw [he,intervalIntegral.integral_finset_sum (fun m _ => hi m),Finset.mul_sum]
  unfold walksMomentLinear
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_const_mul]
  unfold walksMoment
  change fourierNorm*(C m*∫ θ in (-Real.pi)..Real.pi, u θ^m*F θ) =
    C m*(fourierNorm*∫ θ in (-Real.pi)..Real.pi, u θ^m*F θ)
  ring

/-- Coefficients of the four symmetrized pole polynomials, including
the factorial division from the scalar Cauchy formula. -/
def walksPoleCoeff (x c p k q v : ℂ) (n m : ℕ) : ℂ :=
  match n,m with
  | 0,0 => -(v-q)
  | 0,2 => (k+v-q)/2
  | 1,1 => (4*c*p-5*p^2/2+x*(2*q-4*v))/2
  | 1,3 => (c^2/2-3*c*p/2+p^2+x*(-q/2+3*v/2))/2
  | 2,2 => (6*c*p*x-8*p^2*x-4*v*x^2)/6
  | 2,4 => (-3*c*p*x/2+5*p^2*x/2+v*x^2)/6
  | 3,3 => -p^2*x^2/4
  | 3,5 => p^2*x^2/16
  | _,_ => 0

theorem walks_pole_coeff_exact (x c p k q v u : ℂ) (n : ℕ) :
    walksSecondEvenW x c p k q v u 1 n/((n+1).factorial:ℂ) =
      ∑ m ∈ range 6, walksPoleCoeff x c p k q v n m*u^m := by
  rcases n with _|n
  · norm_num [walksSecondEvenW,walksPoleCoeff,Finset.sum_range_succ]; ring
  rcases n with _|n
  · norm_num [walksSecondEvenW,walksPoleCoeff,Finset.sum_range_succ]; ring
  rcases n with _|n
  · norm_num [walksSecondEvenW,walksPoleCoeff,Finset.sum_range_succ]; ring
  rcases n with _|n
  · norm_num [walksSecondEvenW,walksPoleCoeff,Finset.sum_range_succ]; ring
  · simp [walksSecondEvenW,walksPoleCoeff,Finset.sum_range_succ]

theorem walks_angular_response_moment (b B : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (k n : ℕ) (hk : k < 3) :
    walksAngularResponse b B f a k n =
      walksMomentLinear (b 0 a) (f k) (n+1)
        (walksPoleCoeff (B 0 a:ℂ) (B 1 a:ℂ) ((deriv (B 0) a:ℝ):ℂ)
          (B 2 a:ℂ) ((deriv (B 1) a:ℝ):ℂ)
          ((iteratedDeriv 2 (B 0) a/2:ℝ):ℂ) n) 6 := by
  rw [walks_angular_response_even b B f γ hp a ha k hk n]
  rw [← walks_moment_linear_integral b f γ hp a ha k hk (n+1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  dsimp only [walksEvenSecondWeight]
  rw [← walks_pole_coeff_exact]
  ring

/-- The literal second contour and its exterior affine term now
equal the already reduced finite moment expression. -/
theorem walks_second_contour_moment_mass (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) :
    (b 0 a:ℂ)*contourApply (f 0) (γ a)
      (fun z => resolventJet (withoutTop b 2) a z 2 0 (-1))+
      (b 1 a:ℂ)*contourApply (f 0) (γ a)
        (fun z => resolventJet b a z 1 0 (-1)) =
      walksSecondEulerMass (b 0 a:ℂ) (b 1 a:ℂ)
        ((deriv (b 0) a:ℝ):ℂ) ((iteratedDeriv 2 (b 0) a/2:ℝ):ℂ)
        (walksMoment (b 0 a) (f 0)) := by
  rw [walks_second_top_removed_poles b f γ hp a ha,
    walks_first_contour_moment b f γ hp a ha 0 (by omega)]
  simp_rw [walks_angular_response_moment b (withoutTop b 2) f γ hp a ha 0 _ (by omega)]
  have h0 : withoutTop b 2 0 = b 0 := by simp [withoutTop]
  have h1 : withoutTop b 2 1 = b 1 := by simp [withoutTop]
  have h2 : withoutTop b 2 2 a = 0 := by simp [withoutTop]
  rw [h0,h1,h2]
  rw [← walks_second_actual_moment_reduction b f γ hp a ha]
  norm_num [walksMomentLinear,walksPoleCoeff,walksSecondMomentMass,Finset.sum_range_succ]
  ring

/-- The actual compact spectral band admits a uniform local
enlargement of the real scale inside the same holomorphic domain.
Convexity is used only for the segment joining the two endpoints. -/
theorem walks_local_band (U : Set ℂ) (hU : IsOpen U) (hconv : Convex ℝ U)
    (x : ℝ) (hneg : ((-2*x:ℝ):ℂ) ∈ U) (hpos : ((2*x:ℝ):ℂ) ∈ U) :
    ∃ ε > 0, ∀ y ∈ Metric.closedBall x ε, ∀ θ : ℝ, symbol y θ ∈ U := by
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp hU _ hneg
  obtain ⟨s,hs,hssub⟩ := Metric.isOpen_iff.mp hU _ hpos
  let ε := min r s/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro y hy θ
  have hy' : |y-x| ≤ ε := by
    simpa only [Metric.mem_closedBall,Real.dist_eq] using hy
  have her : 2*ε < r := by
    have he := min_le_left r s
    dsimp only [ε]
    linarith
  have hes : 2*ε < s := by
    have he := min_le_right r s
    dsimp only [ε]
    linarith
  have hminus : ((-2*y:ℝ):ℂ) ∈ U := by
    apply hrsub
    rw [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real]
    rw [Real.norm_eq_abs,show -2*y-(-2*x)=(-2)*(y-x) by ring,abs_mul]
    norm_num
    linarith
  have hplus : ((2*y:ℝ):ℂ) ∈ U := by
    apply hssub
    rw [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real]
    rw [Real.norm_eq_abs,show 2*y-2*x=2*(y-x) by ring,abs_mul]
    norm_num
    linarith
  let t := (1+Real.cos θ)/2
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [t]
    exact ⟨by linarith [Real.neg_one_le_cos θ],by linarith [Real.cos_le_one θ]⟩
  have he := walks_segment_mem U hconv _ _ hminus hplus t ht
  have heq : ((-2*y:ℝ):ℂ)+(t:ℂ)*(((2*y:ℝ):ℂ)-((-2*y:ℝ):ℂ)) =
      symbol y θ := by
    unfold symbol t
    push_cast
    ring
  rwa [heq] at he

set_option maxHeartbeats 24000000 in
/-- Differentiation of the actual moments with respect to the scale
of the frozen band. The uniform compact bound permits Mathlib's
dominated differentiation theorem, with no extra profile hypothesis. -/
theorem walks_moment_hasDerivAt (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (x : ℝ) (hneg : ((-2*x:ℝ):ℂ) ∈ U) (hpos : ((2*x:ℝ):ℂ) ∈ U)
    (n m : ℕ) :
    HasDerivAt (fun y : ℝ => walksMoment y g n m)
      (walksMoment x g (n+1) (m+1)) x := by
  obtain ⟨ε,hε,hband⟩ := walks_local_band U hU hconv x hneg hpos
  let u : ℝ → ℂ := fun θ => ((2*Real.cos θ:ℝ):ℂ)
  let F : ℝ → ℝ → ℂ := fun y θ => u θ^m*iteratedDeriv n g (symbol y θ)
  let D : ℝ → ℝ → ℂ := fun y θ => u θ^(m+1)*iteratedDeriv (n+1) g (symbol y θ)
  let μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let K : Set (ℝ × ℝ) := Metric.closedBall x ε ×ˢ Set.Icc (-Real.pi) Real.pi
  have hK : IsCompact K := (isCompact_closedBall x ε).prod isCompact_Icc
  have hθ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsym : Continuous (fun v : ℝ × ℝ => symbol v.1 v.2) := by
    unfold symbol
    fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hmap : MapsTo (fun v : ℝ × ℝ => symbol v.1 v.2) K U :=
    fun v hv => hband v.1 hv.1 v.2
  have hgN := walks_iterated_diff U hU g hg n
  have hgD := walks_iterated_diff U hU g hg (n+1)
  have hD : ContinuousOn (fun v : ℝ × ℝ => D v.1 v.2) K :=
    (((hu.comp continuous_snd).pow (m+1)).continuousOn).mul
      (hgD.continuousOn.comp hsym.continuousOn hmap)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hD
  have hFi (y : ℝ) (hy : y ∈ Metric.closedBall x ε) : Integrable (F y) μ := by
    have hc : Continuous (symbol y) := by unfold symbol; fun_prop
    have hFcont : ContinuousOn (F y) (Set.Icc (-Real.pi) Real.pi) :=
      (hu.pow m).continuousOn.mul
        (hgN.continuousOn.comp hc.continuousOn (fun θ _ => hband y hy θ))
    have hi : IntervalIntegrable (F y) volume (-Real.pi) Real.pi := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hθ] using hFcont
    exact hi.1
  have hxc : x ∈ Metric.closedBall x ε := Metric.mem_closedBall_self hε.le
  have hDc : ContinuousOn (D x) (Set.Icc (-Real.pi) Real.pi) := by
    have hc : Continuous (fun θ : ℝ => (x,θ)) := by fun_prop
    have hmap' : MapsTo (fun θ : ℝ => (x,θ)) (Set.Icc (-Real.pi) Real.pi) K :=
      fun θ h => ⟨hxc,h⟩
    have hh := hD.comp hc.continuousOn hmap'
    simpa only [Function.comp_def,Prod.fst,Prod.snd] using hh
  have hDi : IntervalIntegrable (D x) volume (-Real.pi) Real.pi := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hθ] using hDc
  have hFm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    exact (hFi y (Metric.ball_subset_closedBall hy)).aestronglyMeasurable
  have htmem : ∀ᵐ θ ∂μ, θ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ θ ∂μ, ∀ y ∈ Metric.ball x ε, ‖D y θ‖ ≤ |M| := by
    filter_upwards [htmem] with θ ht
    intro y hy
    exact (hM (y,θ) ⟨Metric.ball_subset_closedBall hy,ht.1.le,ht.2⟩).trans
      (le_abs_self M)
  have hdiff : ∀ᵐ θ ∂μ, ∀ y ∈ Metric.ball x ε,
      HasDerivAt (fun z => F z θ) (D y θ) y := by
    filter_upwards [htmem] with θ ht
    intro y hy
    have hcast : HasDerivAt (fun z : ℝ => (z:ℂ)) 1 y := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=y)).hasDerivAt
    have hline : HasDerivAt (fun z : ℝ => symbol z θ) (u θ) y := by
      convert hcast.mul_const (u θ) using 1
      · funext z
        unfold symbol u
        push_cast
        ring
      · ring
    have hg' := (hgN.differentiableAt (hU.mem_nhds
      (hband y (Metric.ball_subset_closedBall hy) θ))).hasDerivAt
    have h := (hg'.scomp y hline).const_mul ((u θ)^m : ℂ)
    have hD' : D y θ = u θ^m*(u θ*deriv (iteratedDeriv n g) (symbol y θ)) := by
      simp only [D,iteratedDeriv_succ,pow_succ]
      ring
    rw [hD']
    simpa only [F,Function.comp_def,smul_eq_mul] using h
  have hconst : Integrable (fun _ : ℝ => |M|) μ := integrable_const _
  obtain ⟨_,hP⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    hFm (hFi x hxc) hDi.1.aestronglyMeasurable hb hconst hdiff
  have h := hP.const_mul fourierNorm
  simpa only [walksMoment,intervalIntegral.integral_of_le hθ,F,D,μ,u] using h

/-- Local scale domain for the actual holomorphic extension. The
two endpoints and the canonical interval are the only conditions. -/
def walksScaleDomain (U : Set ℂ) : Set ℝ :=
  {x | ((-2*x:ℝ):ℂ) ∈ U ∧ ((2*x:ℝ):ℂ) ∈ U ∧ 0 < x ∧ x < 1/4}

theorem walks_scale_open (U : Set ℂ) (hU : IsOpen U) :
    IsOpen (walksScaleDomain U) := by
  have hn : Continuous (fun x : ℝ => ((-2*x:ℝ):ℂ)) := by fun_prop
  have hp : Continuous (fun x : ℝ => ((2*x:ℝ):ℂ)) := by fun_prop
  exact (hU.preimage hn).inter ((hU.preimage hp).inter
    (isOpen_Ioi.inter isOpen_Iio))

theorem walks_scale_actual (b : Profiles) (f : ℕ → ℂ → ℂ)
    (γ : ℝ → ℝ → ℂ) (hp : ProfileConditions b f γ 3)
    (a : ℝ) (ha : 0 < a) (U : Set ℂ)
    (hband : ∀ x ∈ Set.Icc (-2*b 0 a) (2*b 0 a), (x:ℂ) ∈ U) :
    b 0 a ∈ walksScaleDomain U := by
  obtain ⟨hb,hb'⟩ := walks_actual_band b f γ hp a ha
  exact ⟨hband _ ⟨le_rfl,by linarith⟩,
    hband _ ⟨by linarith,le_rfl⟩,hb,hb'⟩

/-- Real parts of the normalized actual moments. -/
def walksRealMoment (g : ℂ → ℂ) (n m : ℕ) (x : ℝ) : ℝ :=
  (walksMoment x g n m).re

theorem walks_real_moment_deriv (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (x : ℝ) (hx : x ∈ walksScaleDomain U) (n m : ℕ) :
    HasDerivAt (walksRealMoment g n m) (walksRealMoment g (n+1) (m+1) x) x := by
  have hd := walks_moment_hasDerivAt U hU hconv g hg x hx.1 hx.2.1 n m
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
  exact he

/-- Literal real response associated with the canonical weight. -/
def walksCanonicalResponse (k : ℕ) (x : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
    canonicalF k (2*x*Real.cos θ)*Real.cos θ

theorem walks_real_response_canonical (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (k : ℕ) (hcan : ∀ y ∈ Set.Ioo (-(1/2):ℝ) (1/2),
      g (y:ℂ) = (canonicalF k y:ℂ))
    (x : ℝ) (hx : x ∈ walksScaleDomain U) :
    walksRealMoment g 0 1 x/2 = walksCanonicalResponse k x := by
  obtain ⟨ε,hε,hband⟩ := walks_local_band U hU hconv x hx.1 hx.2.1
  have hmem (θ : ℝ) : symbol x θ ∈ U :=
    hband x (Metric.mem_closedBall_self hε.le) θ
  have hreal (θ : ℝ) : 2*x*Real.cos θ ∈ Set.Ioo (-(1/2):ℝ) (1/2) := by
    have hp : 0 ≤ 2*x := by linarith [hx.2.2.1]
    have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hp
    have hr := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hp
    exact ⟨by linarith [hx.2.2.2],by linarith [hx.2.2.2]⟩
  have hs : Continuous (symbol x) := by unfold symbol; fun_prop
  have hc : Continuous (fun θ : ℝ => g (symbol x θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hg.continuousOn.continuousAt (hU.mem_nhds (hmem θ))).comp
      (hs.continuousAt : ContinuousAt (symbol x) θ)
  have hu : Continuous (fun θ : ℝ => ((2*Real.cos θ:ℝ):ℂ)) := by fun_prop
  have hi : IntervalIntegrable (fun θ : ℝ => ((2*Real.cos θ:ℝ):ℂ)*g (symbol x θ))
      volume (-Real.pi) Real.pi := (hu.mul hc).intervalIntegrable _ _
  have he := Complex.reCLM.intervalIntegral_comp_comm hi
  change (∫ θ in (-Real.pi)..Real.pi,
      (((2*Real.cos θ:ℝ):ℂ)*g (symbol x θ)).re) =
      (∫ θ in (-Real.pi)..Real.pi, ((2*Real.cos θ:ℝ):ℂ)*g (symbol x θ)).re at he
  unfold walksRealMoment walksMoment walksCanonicalResponse
  simp only [iteratedDeriv_zero,pow_one]
  unfold fourierNorm
  rw [← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,← he]
  have hval : (∫ θ in (-Real.pi)..Real.pi,
      (((2*Real.cos θ:ℝ):ℂ)*g (symbol x θ)).re) =
      2*(∫ θ in (-Real.pi)..Real.pi,
        canonicalF k (2*x*Real.cos θ)*Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    change (((2*Real.cos θ:ℝ):ℂ)*g ((2*x*Real.cos θ:ℝ):ℂ)).re = _
    rw [hcan _ (hreal θ)]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hval]
  ring

/-- The quarter-period mass identity is local on the entire open
scale domain. This allows differentiation of the actual canonical
profile, not merely equality at one scale. -/
theorem walks_real_response_phi (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (k : ℕ) (hcan : ∀ y ∈ Set.Ioo (-(1/2):ℝ) (1/2),
      g (y:ℂ) = (canonicalF k y:ℂ))
    (x : ℝ) (hx : x ∈ walksScaleDomain U) :
    x*(walksRealMoment g 0 1 x/2) = phi k (2*x) := by
  have hx0 := hx.2.2.1
  have hx1 := hx.2.2.2
  rw [walks_real_response_canonical U hU hconv g hg k hcan x hx]
  obtain ⟨ε,hε,hband⟩ := walks_local_band U hU hconv x hx.1 hx.2.1
  have hs : Continuous (symbol x) := by unfold symbol; fun_prop
  have hreal (θ : ℝ) : 2*x*Real.cos θ ∈ Set.Ioo (-(1/2):ℝ) (1/2) := by
    have hp : 0 ≤ 2*x := by linarith
    have hl := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hp
    have hr := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hp
    exact ⟨by linarith,by linarith⟩
  have hc : Continuous (fun θ : ℝ => canonicalF k (2*x*Real.cos θ)) := by
    have he : (fun θ : ℝ => canonicalF k (2*x*Real.cos θ)) =
        (fun θ : ℝ => (g (symbol x θ)).re) := by
      funext θ
      change canonicalF k (2*x*Real.cos θ) = (g ((2*x*Real.cos θ:ℝ):ℂ)).re
      rw [hcan _ (hreal θ),Complex.ofReal_re]
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro θ
    have hmem : symbol x θ ∈ U := hband x (Metric.mem_closedBall_self hε.le) θ
    exact Complex.continuous_re.continuousAt.comp
      ((hg.continuousOn.continuousAt (hU.mem_nhds hmem)).comp
        (hs.continuousAt : ContinuousAt (symbol x) θ))
  have ho : ∀ y ∈ Set.Icc (-2*x) (2*x),
      canonicalF k (-y) = -canonicalF k y := by
    intro y hy
    exact walks_canonical_odd k y ⟨by linarith [hy.1],by linarith [hy.2]⟩
  unfold walksCanonicalResponse
  rw [walks_quarter_period x hx0.le (canonicalF k) hc ho]
  unfold phi
  have he : (∫ θ in (0:ℝ)..(Real.pi/2),
      2*x*Real.sin θ*canonicalF k (2*x*Real.sin θ)) =
      2*x*(∫ θ in (0:ℝ)..(Real.pi/2),
        canonicalF k (2*x*Real.sin θ)*Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    ring
  rw [he]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem walks_phi_zero_H : phi 0 = UniformLanczos.Profile.H := by
  funext x
  unfold phi UniformLanczos.Profile.H UniformLanczos.Hint
  simp only [canonical_f_zero]
  congr 1
  exact (one_div Real.pi).symm

/-- All three Euler derivatives of the leading response, expressed
as literal real moments on the open scale domain. -/
theorem walks_euler_response_moments (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (hcan : ∀ y ∈ Set.Ioo (-(1/2):ℝ) (1/2), g (y:ℂ) = (canonicalF 0 y:ℂ))
    (x : ℝ) (hx : x ∈ walksScaleDomain U) :
    let M := walksRealMoment g
    frozenResponse x = M 0 1 x/2 ∧
    eulerDerivative frozenResponse x = x*M 1 2 x/2 ∧
    eulerDerivative (eulerDerivative frozenResponse) x =
      (x*M 1 2 x+x^2*M 2 3 x)/2 ∧
    eulerDerivative (eulerDerivative (eulerDerivative frozenResponse)) x =
      (x*M 1 2 x+3*x^2*M 2 3 x+x^3*M 3 4 x)/2 := by
  let M := walksRealMoment g
  have hO := walks_scale_open U hU
  have h0 (y : ℝ) (hy : y ∈ walksScaleDomain U) :
      frozenResponse y = M 0 1 y/2 :=
    (walks_real_response_canonical U hU hconv g hg 0 hcan y hy).symm
  have h1 (y : ℝ) (hy : y ∈ walksScaleDomain U) :
      eulerDerivative frozenResponse y = y*M 1 2 y/2 := by
    have hd := (walks_real_moment_deriv U hU hconv g hg y hy 0 1).div_const 2
    have he : frozenResponse =ᶠ[𝓝 y] (fun t => M 0 1 t/2) := by
      filter_upwards [hO.mem_nhds hy] with t ht
      exact h0 t ht
    have hv := (hd.congr_of_eventuallyEq he).deriv
    unfold eulerDerivative
    rw [hv]
    ring
  have h2 (y : ℝ) (hy : y ∈ walksScaleDomain U) :
      eulerDerivative (eulerDerivative frozenResponse) y =
        (y*M 1 2 y+y^2*M 2 3 y)/2 := by
    have hd := ((hasDerivAt_id y).mul
      (walks_real_moment_deriv U hU hconv g hg y hy 1 2)).div_const 2
    have he : eulerDerivative frozenResponse =ᶠ[𝓝 y]
        (fun t => t*M 1 2 t/2) := by
      filter_upwards [hO.mem_nhds hy] with t ht
      exact h1 t ht
    have hv := (hd.congr_of_eventuallyEq he).deriv
    change y*deriv (eulerDerivative frozenResponse) y = _
    rw [hv]
    simp only [id_eq]
    change y*((1*M 1 2 y+y*M 2 3 y)/2) = _
    ring
  have hd1 := (hasDerivAt_id x).mul
    (walks_real_moment_deriv U hU hconv g hg x hx 1 2)
  have hd2 := ((hasDerivAt_id x).fun_pow 2).mul
    (walks_real_moment_deriv U hU hconv g hg x hx 2 3)
  have hd := (hd1.add hd2).div_const 2
  have he : eulerDerivative (eulerDerivative frozenResponse) =ᶠ[𝓝 x]
      (fun t => (t*M 1 2 t+t^2*M 2 3 t)/2) := by
    filter_upwards [hO.mem_nhds hx] with t ht
    exact h2 t ht
  have hv := (hd.congr_of_eventuallyEq he).deriv
  refine ⟨h0 x hx,h1 x hx,h2 x hx,?_⟩
  change x*deriv (eulerDerivative (eulerDerivative frozenResponse)) x = _
  rw [hv]
  simp only [id_eq]
  norm_num at *
  <;> ring

/-- First and second derivatives of Phi with the true change of
scale x ↦ 2x, derived from the local response mass identity. -/
theorem walks_phi_derivative_moments (U : Set ℂ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (k : ℕ) (hcan : ∀ y ∈ Set.Ioo (-(1/2):ℝ) (1/2),
      g (y:ℂ) = (canonicalF k y:ℂ))
    (x : ℝ) (hx : x ∈ walksScaleDomain U) :
    let M := walksRealMoment g
    deriv (phi k) (2*x) = (M 0 1 x+x*M 1 2 x)/4 ∧
    iteratedDeriv 2 (phi k) (2*x) = (2*M 1 2 x+x*M 2 3 x)/8 := by
  let M := walksRealMoment g
  have hO := walks_scale_open U hU
  have h1 (y : ℝ) (hy : y ∈ walksScaleDomain U) :
      HasDerivAt (phi k) ((M 0 1 y+y*M 1 2 y)/4) (2*y) := by
    have hd := ((hasDerivAt_id y).mul
      (walks_real_moment_deriv U hU hconv g hg y hy 0 1)).div_const 2
    have hl : HasDerivAt (fun t : ℝ => t/2) (1/2) (2*y) := by
      simpa using (hasDerivAt_id (2*y)).div_const 2
    have hy' : (2*y)/2 = y := by ring
    -- The local identity at t/2 transfers the derivative to Phi.
    have he : phi k =ᶠ[𝓝 (2*y)] (fun t => (t/2)*M 0 1 (t/2)/2) := by
      have hc : Continuous (fun t : ℝ => t/2) := by fun_prop
      have hpre : IsOpen ((fun t : ℝ => t/2) ⁻¹' walksScaleDomain U) := hO.preimage hc
      have hmem : 2*y ∈ (fun t : ℝ => t/2) ⁻¹' walksScaleDomain U := by
        change (2*y)/2 ∈ walksScaleDomain U
        rwa [hy']
      filter_upwards [hpre.mem_nhds hmem] with t ht
      have hm := walks_real_response_phi U hU hconv g hg k hcan (t/2) ht
      rw [show 2*(t/2)=t by ring] at hm
      linarith only [hm]
    have hd' : HasDerivAt (fun t => (t/2)*M 0 1 (t/2)/2)
        ((M 0 1 y+y*M 1 2 y)/4) (2*y) := by
      have hh' := (show HasDerivAt (fun t => t*M 0 1 t/2)
        ((1*M 0 1 y+y*M 1 2 y)/2) ((2*y)/2) by
          rw [hy']; exact hd).comp (2*y) hl
      convert hh' using 1 <;> simp only [Function.comp_def,one_mul] <;> ring
    exact hd'.congr_of_eventuallyEq he
  have hfirst := (h1 x hx).deriv
  have hd1 := walks_real_moment_deriv U hU hconv g hg x hx 0 1
  have hd2 := (hasDerivAt_id x).mul
    (walks_real_moment_deriv U hU hconv g hg x hx 1 2)
  have hd := (hd1.add hd2).div_const 4
  have hl : HasDerivAt (fun t : ℝ => t/2) (1/2) (2*x) := by
    simpa using (hasDerivAt_id (2*x)).div_const 2
  have hx' : (2*x)/2 = x := by ring
  have he : deriv (phi k) =ᶠ[𝓝 (2*x)]
      (fun t => (M 0 1 (t/2)+(t/2)*M 1 2 (t/2))/4) := by
    have hc : Continuous (fun t : ℝ => t/2) := by fun_prop
    have hpre : IsOpen ((fun t : ℝ => t/2) ⁻¹' walksScaleDomain U) := hO.preimage hc
    have hmem : 2*x ∈ (fun t : ℝ => t/2) ⁻¹' walksScaleDomain U := by
      change (2*x)/2 ∈ walksScaleDomain U
      rwa [hx']
    filter_upwards [hpre.mem_nhds hmem] with t ht
    have hm := (h1 (t/2) ht).deriv
    rwa [show 2*(t/2)=t by ring] at hm
  have hd' : HasDerivAt (fun t => (M 0 1 (t/2)+(t/2)*M 1 2 (t/2))/4)
      ((2*M 1 2 x+x*M 2 3 x)/8) (2*x) := by
    have hh := (show HasDerivAt (fun t => (M 0 1 t+t*M 1 2 t)/4)
      ((M 1 2 x+(1*M 1 2 x+x*M 2 3 x))/4) ((2*x)/2) by
        rw [hx']; exact hd).comp (2*x) hl
    convert hh using 1 <;> simp only [Function.comp_def,one_mul] <;> ring
  refine ⟨hfirst,?_⟩
  rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero]
  exact (hd'.congr_of_eventuallyEq he).deriv

/-- Full gate retains the analytic transport itself as a conclusion,
in addition to the explicit formulas of the revised manuscript.
The recurrence hypotheses are explicit; no coefficient identity is
included as an input to this gate. -/
def FinalStatement : Prop :=
  ∀ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
    ProfileConditions b f γ 3 →
    ContourIdentification b f γ ∧ ExplicitFormulae b

end UniformLanczos.Theorem516ExplicitWalksContract
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.recursion_to_explicit

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.freud_open_first_withoutTop
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.freud_open_second_withoutTop

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_frozen_difference
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_spatial_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_spatial_tsum_zero

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_spatial_summable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_jet_withoutTop_zero

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_actual_band
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_contour_reduction

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_cauchy_product_integrable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_cauchy_exchange
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_jet_affine

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_symbol_band
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_cauchy_regular_part
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_scalar_cauchy_remainder
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_prefix_first

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_segment_mem
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_convex_primitive
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_closed_regular_integral
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_scalar_cauchy_one
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_canonical_fourier

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_Ip_odd
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_kappa_two_even
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_kappa_three_odd
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_canonical_one_odd
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_canonical_fourier_real
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_quarter_period
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_identification

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_jet_expansion
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_frozen_canonical
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_full_first_contour
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_contour_reduction

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_square_summable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_single_insertion
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_jet_spatial_reduction
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_closed_pole_two
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_scalar_cauchy_two

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_double_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_double_weight_summable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_double_mixed_summable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_double_mixed_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_double_mixed_pair_zero

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_deriv_monomial
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_euler_monomial
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_monomial_response_scale
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_monomial_spatial_differential
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_monomial_mass_second
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_freud_monomial_differential

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_cumulant_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_raw_phase_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_normalized_reflection
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_denominator_even
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_numerator_odd
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_canonical_odd
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_frozen_phi
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_frozen_removed

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_coefficient
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_integral
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_integrable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_denominator
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_resolvent
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_shift
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_shift_multiplier
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_shift_cauchy

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_interval
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_mode_deriv
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_coordinate
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_coordinate_square
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_left
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_right
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_weighted_bonds
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_quadratic_bonds

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_add
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_smul
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_weighted_coeff
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_quadratic_coeff
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_circle_insertion
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_deriv_correct
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_shift
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_weighted
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_quadratic
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_bond_coeff
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_insertion
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_zero_actual
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_one_actual
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_two_actual

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_pole_integrable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_pole_zero
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_pole_step
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_pole_all
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_scalar_cauchy_all
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_multiplier_cauchy_all

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_scalar_at
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_character_at
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_inverse_at
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_plus_at
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_eval_times_at
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_poles
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_poles
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_weight_continuous
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_multiplier

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_multiplier_outer_integrable
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_contour_poles
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_top_removed_poles

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_spatial_ibp
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_single_spatial_ibp
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_mixed_spatial_ibp
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_double_spatial_ibp
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_constant_mass_ibp
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_primitive_zero

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_even_algebra
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_mode_pair
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_mode_sum
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_weight_even
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_iterated_diff
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_derivative_continuous
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_response_even

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_ibp_integral_zero
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_ibp_canonical_zero

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_moment_ibp
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_moment_reduction
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_actual_moment_reduction

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_first_contour_moment
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_moment_linear_integral
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_pole_coeff_exact
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_angular_response_moment
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_second_contour_moment_mass

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_local_band
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_moment_hasDerivAt

#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_scale_open
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_scale_actual
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_real_moment_deriv
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_real_response_canonical
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_real_response_phi
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_phi_zero_H
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_euler_response_moments
#print axioms UniformLanczos.Theorem516ExplicitWalksContract.walks_phi_derivative_moments
