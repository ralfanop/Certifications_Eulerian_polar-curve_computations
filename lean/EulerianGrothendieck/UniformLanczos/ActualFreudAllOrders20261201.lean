import UniformLanczos.ActualOrthogonalJacobi20261130
import UniformLanczos.FreudActualParts20261129
import UniformLanczos.ActualTailAbsorption20261129
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.Rate514ConcreteBridge UniformLanczos.Theorem59
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
open UniformLanczos.Rate514ActualIntegralResidual
open UniformLanczos.FreudActualParts20261129
open UniformLanczos.ActualTailAbsorption20261129
namespace UniformLanczos.ActualFreudAllOrders20261201

def actualPoly (M : ℕ) (hM : 4 ≤ M) (n : ℕ) (x : ℝ) : ℝ :=
  (normalized M hM n).eval x

theorem actualPoly_continuous (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    Continuous (actualPoly M hM n) := (normalized M hM n).continuous

theorem actualPoly_normalization (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    ∫ x : ℝ, actualPoly M hM n x ^ 2 * gM M x = 1 := by
  have h := normalized_norm M hM n
  change (∫ x : ℝ, (normalized M hM n * normalized M hM n).eval x * gM M x) = 1 at h
  simpa [actualPoly,Polynomial.eval_mul,pow_two] using h

theorem monic_derivative_pair (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    momentFunctional M hM ((P M hM (n+1)).derivative * P M hM n) =
      ((n:ℝ)+1)*normSq M hM n := by
  let L := momentFunctional M hM
  let R := (P M hM (n+1)).derivative - C ((n:ℝ)+1)*P M hM n
  have hp (i : ℕ) : (P M hM i).natDegree=i := (family_degree_monic L i).1
  have hm (i : ℕ) : (P M hM i).Monic := (family_degree_monic L i).2
  have hd : R.degree < (n:WithBot ℕ) := by
    apply (Polynomial.degree_lt_iff_coeff_zero R n).2
    intro k hk
    unfold R
    rw [Polynomial.coeff_sub,Polynomial.coeff_derivative,Polynomial.coeff_C_mul]
    by_cases he : k=n
    · subst k
      have h0 := (hm n).coeff_natDegree
      have h1 := (hm (n+1)).coeff_natDegree
      rw [hp] at h0 h1
      rw [h0,h1]
      push_cast
      ring
    · have h0 : (P M hM n).coeff k=0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp]; omega)
      have h1 : (P M hM (n+1)).coeff (k+1)=0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp]; omega)
      rw [h0,h1]
      ring
  have ho : L (R*P M hM n)=0 := by
    by_cases hz : R=0
    · simp [hz]
    · have hn : R.natDegree < n := by
        rw [Polynomial.degree_eq_natDegree hz] at hd
        exact_mod_cast hd
      exact lower_degree_orthogonal L (moment_square_pos M hM) R n hn
  have he : (P M hM (n+1)).derivative = C ((n:ℝ)+1)*P M hM n + R := by
    unfold R
    abel
  change L ((P M hM (n+1)).derivative * P M hM n) = _
  rw [he,add_mul,map_add,ho,add_zero,mul_assoc,← Polynomial.smul_eq_C_mul,map_smul]
  rfl

theorem monic_reverse_derivative_pair (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    momentFunctional M hM (P M hM (n+1)*(P M hM n).derivative)=0 := by
  rw [mul_comm]
  apply lower_degree_orthogonal (momentFunctional M hM) (moment_square_pos M hM)
  have hh := Polynomial.natDegree_derivative_le (P M hM n)
  have hd : (P M hM n).natDegree = n := (family_degree_monic (momentFunctional M hM) n).1
  rw [hd] at hh
  omega

theorem actual_bond_ratio (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    actualBond M ((n:ℤ)+1) =
      Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h0 := normSq_pos M hM n
  have h1 := normSq_pos M hM (n+1)
  have hr := actual_beta_ratio M hM n
  have hb : 0 < betaM M (n+1) := by
    have hh : 0 < betaM M (n+1)/(M:ℝ)^2 := by rw [hr]; positivity
    have he := (lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp hh
    simpa only [zero_mul] using he
  have he : (Real.sqrt (betaM M (n+1))/(M:ℝ))^2 =
      (Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n))^2 := by
    rw [div_pow,div_pow,Real.sq_sqrt hb.le,Real.sq_sqrt h0.le,Real.sq_sqrt h1.le,hr]
  have hleft : 0 ≤ Real.sqrt (betaM M (n+1))/(M:ℝ) := by positivity
  have hright : 0 ≤ Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n) := by positivity
  rw [actualBond,if_pos (by omega : (0:ℤ)<(n:ℤ)+1),show ((n:ℤ)+1).toNat=n+1 by omega]
  nlinarith

theorem actual_bond_pos (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    0 < actualBond M ((n:ℤ)+1) := by
  rw [actual_bond_ratio M hM n]
  exact div_pos (Real.sqrt_pos.2 (normSq_pos M hM _)) (Real.sqrt_pos.2 (normSq_pos M hM _))

/-- Integration over the whole line equals integration on the support,
including the two endpoints where the literal B-spline vanishes. -/
theorem integral_support (M : ℕ) (hM : 4 ≤ M) (f : ℝ → ℝ) :
    (∫ x in (-(1/2:ℝ))..(1/2), f x*gM M x) =
      ∫ x : ℝ, f x*gM M x := by
  rw [intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : (1/2:ℝ) ≤ |x| := by
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  rw [actual_gM_zero_closed_outside (by omega : 3 ≤ M) h,mul_zero]

/-- Exact reciprocal Freud identity for the actual normalized Gram-Schmidt
polynomials of the scaled B-spline moment functional. -/
theorem actual_freud_identity (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    (∫ x : ℝ, deriv (φM M) x * (actualPoly M hM (n+1) x * actualPoly M hM n x)*gM M x) =
      ((n:ℝ)+1)/((M:ℝ)*actualBond M ((n:ℤ)+1)) := by
  let p := P M hM (n+1)
  let q := P M hM n
  have hparts := actual_parts M hM p.eval q.eval p.derivative.eval q.derivative.eval
    (fun x => p.hasDerivAt x) (fun x => q.hasDerivAt x)
    p.derivative.continuous q.derivative.continuous
  have hL : (∫ x in (-(1/2:ℝ))..(1/2),
      (p.derivative.eval x*q.eval x+p.eval x*q.derivative.eval x)*gM M x) =
      ((n:ℝ)+1)*normSq M hM n := by
    rw [integral_support M hM]
    have h := congrArg (momentFunctional M hM) (show p.derivative*q+p*q.derivative =
        p.derivative*q+p*q.derivative by rfl)
    have h' : momentFunctional M hM (p.derivative*q+p*q.derivative) =
        ((n:ℝ)+1)*normSq M hM n := by
      rw [map_add]
      change momentFunctional M hM ((P M hM (n+1)).derivative*P M hM n)+
        momentFunctional M hM (P M hM (n+1)*(P M hM n).derivative) = _
      rw [monic_derivative_pair,monic_reverse_derivative_pair,add_zero]
    change (∫ x : ℝ, (p.derivative*q+p*q.derivative).eval x*gM M x) = _ at h'
    simpa only [Polynomial.eval_add,Polynomial.eval_mul] using h'
  have hR : (∫ x in (-(1/2:ℝ))..(1/2), p.eval x*q.eval x*(deriv (φM M) x*gM M x)) =
      ∫ x : ℝ, deriv (φM M) x*(p.eval x*q.eval x)*gM M x := by
    have he : (fun x : ℝ => p.eval x*q.eval x*(deriv (φM M) x*gM M x)) =
        fun x => (deriv (φM M) x*(p.eval x*q.eval x))*gM M x := by funext x; ring
    rw [he,integral_support M hM]
  rw [hL,hR] at hparts
  let a := Real.sqrt (normSq M hM (n+1))
  let b := Real.sqrt (normSq M hM n)
  have ha : 0 < a := Real.sqrt_pos.2 (normSq_pos M hM _)
  have hb : 0 < b := Real.sqrt_pos.2 (normSq_pos M hM _)
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hs : b^2=normSq M hM n := Real.sq_sqrt (normSq_pos M hM n).le
  have he : (fun x : ℝ => deriv (φM M) x*(actualPoly M hM (n+1) x*actualPoly M hM n x)*gM M x) =
      fun x => (a⁻¹*b⁻¹)*(deriv (φM M) x*(p.eval x*q.eval x)*gM M x) := by
    funext x
    unfold actualPoly normalized
    simp only [Polynomial.eval_smul,smul_eq_mul]
    change _ = _
    dsimp [a,b,p,q]
    ring
  rw [he,integral_const_mul,actual_bond_ratio M hM n]
  change a⁻¹*b⁻¹*(∫ x : ℝ, deriv (φM M) x*(p.eval x*q.eval x)*gM M x) =
    ((n:ℝ)+1)/((M:ℝ)*(a/b))
  have hI : (∫ x : ℝ, deriv (φM M) x*(p.eval x*q.eval x)*gM M x) =
      ((n:ℝ)+1)*b^2/(M:ℝ) := by
    apply (eq_div_iff hm).2
    rw [hs]
    linarith only [hparts]
  rw [hI]
  field_simp [ha.ne',hb.ne',hm] <;> ring

theorem actual_integral_residual_bound_any (M : ℕ) (hM : 4 ≤ M)
    (f p q : ℝ → ℝ) (hf : Continuous f) (hp : Continuous p) (hq : Continuous q)
    {r A Cf T₁ T₂ : ℝ} (hA : 0 ≤ A) (hCf : 0 ≤ Cf)
    (hp1 : ∫ x, p x^2*gM M x = 1) (hq1 : ∫ x, q x^2*gM M x = 1)
    (hinner : ∀ x, |x| < r → |f x-deriv (φM M) x| ≤ A)
    (hfb : ∀ x, |f x| ≤ Cf)
    (hTp : tailMass M p r ≤ T₁) (hTq : tailMass M q r ≤ T₁)
    (hTw : weightedTail M p q r ≤ T₂) :
    |actualResidual M f p q| ≤ A+Cf*T₁+T₂ := by
  let S : Set ℝ := {x | r ≤ |x|}
  let F : ℝ → ℝ := fun x => (f x-deriv (φM M) x)*(p x*q x)*gM M x
  let U : ℝ → ℝ := fun x => |p x*q x| *gM M x
  let P : ℝ → ℝ := fun x => p x^2*gM M x
  let Q : ℝ → ℝ := fun x => q x^2*gM M x
  let V : ℝ → ℝ := fun x => |p x*q x| *|deriv (φM M) x| *gM M x
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hF : Integrable F := actualResidual_integrable M hM f p q hf hp hq
  have hU : Integrable U := cross_integrable M hM p q hp hq
  have hP : Integrable P := square_supported_integrable M hM p hp
  have hQ : Integrable Q := square_supported_integrable M hM q hq
  have hV : Integrable V := by
    apply continuous_supported_integrable
    · exact weighted_integrand_continuous M hM p q hp hq
    · intro x hx
      dsimp [V]
      rw [actual_gM_zero_closed_outside (by omega : 3 ≤ M) hx.le,mul_zero]
  have hu : ∫ x, U x ≤ 1 := normalized_cross M hM p q hp hq hp1 hq1
  have hAM : 0 ≤ A := by positivity
  have hin : |∫ x in Sᶜ, F x| ≤ A := by
    calc
      _ ≤ ∫ x in Sᶜ, |F x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Sᶜ, (A)*U x := by
        apply setIntegral_mono_on hF.abs.integrableOn (hU.const_mul _).integrableOn hS.compl
        intro x hx
        have hx' : |x| < r := by simpa [S] using hx
        simp only [F,U,abs_mul,abs_of_nonneg (actual_gM_nonneg M x),mul_assoc]
        exact mul_le_mul_of_nonneg_right (hinner x hx')
          (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (actual_gM_nonneg M x)))
      _ ≤ ∫ x, (A)*U x :=
        setIntegral_le_integral (hU.const_mul _) (Filter.Eventually.of_forall fun x => by
          dsimp [U]; exact mul_nonneg hAM (mul_nonneg (abs_nonneg _) (actual_gM_nonneg M x)))
      _ = (A)*(∫ x, U x) := integral_const_mul _ _
      _ ≤ (A)*1 := mul_le_mul_of_nonneg_left hu hAM
      _ = _ := mul_one _
  have hsum : Integrable (fun x => Cf*((P x+Q x)/2)+V x) :=
    (((hP.add hQ).div_const 2).const_mul Cf).add hV
  have hout : |∫ x in S, F x| ≤ Cf*T₁+T₂ := by
    calc
      _ ≤ ∫ x in S, |F x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in S, Cf*((P x+Q x)/2)+V x := by
        apply setIntegral_mono_on hF.abs.integrableOn hsum.integrableOn hS
        intro x _
        have hg := actual_gM_nonneg M x
        have hcross := cross_pointwise (p x) (q x)
        have h1 := mul_le_mul (hfb x) hcross (abs_nonneg _) hCf
        have h2 := mul_le_mul_of_nonneg_right (abs_sub (f x) (deriv (φM M) x))
          (mul_nonneg (abs_nonneg (p x*q x)) hg)
        have h3 := mul_le_mul_of_nonneg_right h1 hg
        simp only [F,P,Q,V,abs_mul,abs_of_nonneg hg] at *
        nlinarith
      _ = Cf*((∫ x in S, P x)+(∫ x in S, Q x))/2 + ∫ x in S, V x := by
        have hi : Integrable (fun x => Cf*((P x+Q x)/2)) (volume.restrict S) :=
          (((hP.add hQ).div_const 2).const_mul Cf).integrableOn
        have hv : Integrable V (volume.restrict S) := hV.integrableOn
        rw [integral_add hi hv, integral_const_mul,integral_div,integral_add hP.integrableOn hQ.integrableOn]
        ring
      _ ≤ Cf*T₁+T₂ := by
        change (∫ x in S, P x) ≤ T₁ at hTp
        change (∫ x in S, Q x) ≤ T₁ at hTq
        change (∫ x in S, V x) ≤ T₂ at hTw
        have h := mul_le_mul_of_nonneg_left (show ((∫ x in S, P x)+(∫ x in S, Q x))/2 ≤ T₁ by linarith) hCf
        linarith
  unfold actualResidual
  change |∫ x, F x| ≤ _
  rw [← integral_add_compl hS hF]
  exact (abs_add_le _ _).trans (by linarith)


/-- Actual Freud residual, with the true coefficients and no normalization
or integration-by-parts premise. Interior expansion and tail estimates
are retained as analytical inputs. -/
theorem actual_freud_residual_order (M : ℕ) (hM : 4 ≤ M) (n N : ℕ)
    (f : ℝ → ℝ) (hf : Continuous f) (r A Cf T₁ T₂ : ℝ)
    (hA : 0 ≤ A) (hCf : 0 ≤ Cf)
    (hinner : ∀ x, |x| < r → |f x-deriv (φM M) x| ≤ A/(M:ℝ)^N)
    (hfb : ∀ x, |f x| ≤ Cf)
    (hTp : tailMass M (actualPoly M hM (n+1)) r ≤ T₁/(M:ℝ)^N)
    (hTq : tailMass M (actualPoly M hM n) r ≤ T₁/(M:ℝ)^N)
    (hTw : weightedTail M (actualPoly M hM (n+1)) (actualPoly M hM n) r ≤ T₂/(M:ℝ)^N) :
    |(∫ x : ℝ, f x*(actualPoly M hM (n+1) x*actualPoly M hM n x)*gM M x) -
        ((n:ℝ)+1)/((M:ℝ)*actualBond M ((n:ℤ)+1))| ≤
      (A+Cf*T₁+T₂)/(M:ℝ)^N := by
  let p := actualPoly M hM (n+1)
  let q := actualPoly M hM n
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hp := actualPoly_continuous M hM (n+1)
  have hq := actualPoly_continuous M hM n
  have hF : Integrable (fun x => f x*(p x*q x)*gM M x) := by
    apply continuous_supported_integrable
    · exact (hf.mul (hp.mul hq)).mul (actual_gM_continuous (by omega : 3 ≤ M))
    · intro x hx
      rw [actual_gM_zero_closed_outside (by omega : 3 ≤ M) hx.le,mul_zero]
  have hG : Integrable (fun x => deriv (φM M) x*(p x*q x)*gM M x) := by
    have he : (fun x : ℝ => deriv (φM M) x*(p x*q x)*gM M x) =
        fun x => (-(deriv (gM M) x)/(M:ℝ))*(p x*q x) := by
      funext x
      rw [show deriv (φM M) x*(p x*q x)*gM M x =
          (deriv (φM M) x*gM M x)*(p x*q x) by ring,signed_log_deriv_global hM]
    rw [he]
    apply continuous_supported_integrable
    · exact (((actual_gM_deriv_continuous hM).neg).div_const _).mul (hp.mul hq)
    · intro x hx
      rw [actual_deriv_zero_closed_outside hM hx.le]
      simp
  have hR : actualResidual M f p q =
      (∫ x : ℝ, f x*(p x*q x)*gM M x) -
        ((n:ℝ)+1)/((M:ℝ)*actualBond M ((n:ℤ)+1)) := by
    unfold actualResidual
    simp_rw [sub_mul]
    rw [integral_sub hF hG]
    rw [actual_freud_identity M hM n]
  have h := actual_integral_residual_bound_any M hM f p q hf hp hq
    (div_nonneg hA (pow_nonneg hm.le _)) hCf
    (actualPoly_normalization M hM _) (actualPoly_normalization M hM _)
    hinner hfb hTp hTq hTw
  rw [hR] at h
  calc
    _ ≤ A/(M:ℝ)^N+Cf*(T₁/(M:ℝ)^N)+T₂/(M:ℝ)^N := h
    _ = _ := by ring

end UniformLanczos.ActualFreudAllOrders20261201
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actualPoly_continuous
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actualPoly_normalization
#print axioms UniformLanczos.ActualFreudAllOrders20261201.monic_derivative_pair
#print axioms UniformLanczos.ActualFreudAllOrders20261201.monic_reverse_derivative_pair
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actual_bond_ratio
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actual_bond_pos
#print axioms UniformLanczos.ActualFreudAllOrders20261201.integral_support
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actual_freud_identity
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actual_integral_residual_bound_any
#print axioms UniformLanczos.ActualFreudAllOrders20261201.actual_freud_residual_order
