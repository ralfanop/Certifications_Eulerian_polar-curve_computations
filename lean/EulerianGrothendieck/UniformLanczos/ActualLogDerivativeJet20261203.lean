import UniformLanczos.ActualGaussianExactTruncation20261203
import UniformLanczos.ActualSaddleLogDerivative20261203
import Mathlib.Algebra.Polynomial.Div

noncomputable section
open Complex Polynomial Finset Set
open EulerianBridge.Saddle.ActualGaussianMomentCoefficients20261203
open EulerianBridge.Saddle.ActualGaussianExactTruncation20261203
open EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
namespace EulerianBridge.Saddle.ActualLogDerivativeJet20261203

/-- Denominator and numerator in the literal small parameter h=1/M. -/
def denominatorJet (s : ℝ) (N : ℕ) : ℂ[X] :=
  ∑ q ∈ range (N+1),C (normalizedCoeff s (2*N+1) (2*N+2) 0 (2*q))*X^q

def numeratorJet (s : ℝ) (N : ℕ) : ℂ[X] :=
  ∑ q ∈ range (N+1),C (normalizedCoeff s (2*N+1) (2*N+2) 1 (2*q+1))*X^q

theorem normalized_zero_coefficient (s : ℝ) (N L : ℕ) :
    normalizedCoeff s N (L+1) 0 0=1 := by
  have hraw : (rawPhase s N).coeff 0=0 := by rw [raw_coefficient]; simp
  unfold normalizedCoeff
  rw [Finset.sum_range_succ']
  have hz : (∑ m ∈ range L, ((m+1).factorial:ℂ)⁻¹*
      ((rawPhase s N)^(m+1)).coeff 0*μ (κ 2 s) (0+0+2*(m+1)))=0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero,hraw,zero_pow (by omega),mul_zero,zero_mul]
  rw [hz]
  simp [μ]

theorem denominator_constant (s : ℝ) (N : ℕ) :
    (denominatorJet s N).coeff 0=1 := by
  unfold denominatorJet
  rw [Polynomial.finset_sum_coeff,Finset.sum_range_succ']
  simp only [Polynomial.coeff_C_mul_X_pow]
  have hz : (∑ j ∈ range N, if 0=j+1 then
      normalizedCoeff s (2*N+1) (2*N+2) 0 (2*(j+1)) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp
  rw [hz]
  simp only [if_pos rfl,zero_add,mul_zero]
  exact normalized_zero_coefficient s (2*N+1) (2*N+1)

theorem geometric_jet (u : ℂ[X]) (N : ℕ) :
    (1-u)*(∑ j ∈ range N,u^j)=1-u^N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring

def quotientJet (p q : ℂ[X]) (N : ℕ) : ℂ[X] :=
  p*∑ j ∈ range N,(1-q)^j

/-- Exact construction of the quotient jet, with an explicit
factor of h^N in the residual. -/
theorem quotient_jet_factor (p q : ℂ[X]) (N : ℕ) (hq : q.coeff 0=1) :
    ∃ R : ℂ[X], q*quotientJet p q N-p=X^N*R := by
  have hu : X^1 ∣ 1-q := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    have : j=0 := by omega
    subst j
    simp [hq]
  obtain ⟨v,hv⟩ := hu
  have hv' : 1-q=X*v := by simpa only [pow_one] using hv
  refine ⟨-p*v^N,?_⟩
  have hprod : q*quotientJet p q N=p*((1-(1-q))*(∑ j ∈ range N,(1-q)^j)) := by
    unfold quotientJet
    ring
  rw [hprod,geometric_jet,hv',mul_pow]
  ring

/-- Transfer the normalized Fourier error and the polynomial residual
to the literal quotient. The denominator lower bound is explicit. -/
theorem quotient_residual_bound (A B Q D : ℂ) (h μ₀ C₀ C₁ K R : ℝ)
    (N : ℕ) (hh : 0≤h) (hμ : 0<μ₀) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
    (hK : 0≤K) (hR : 0≤R) (hden : μ₀≤‖D‖)
    (hD : ‖D-B‖≤C₀*h^N) (hA : ‖A-Q‖≤C₁*h^N)
    (P : ℂ) (hP : ‖P‖≤K) (hres : ‖Q-B*P‖≤R*h^N) :
    ‖A/D-P‖≤((C₁+C₀*K+R)/μ₀)*h^N := by
  have hd : D≠0 := norm_pos_iff.mp (hμ.trans_le hden)
  have he : A/D-P=(A-D*P)/D := by field_simp [hd] <;> ring
  have hs : A-D*P=(A-Q)+(Q-B*P)+(B-D)*P := by ring
  rw [he,norm_div,hs]
  have hb := hD
  rw [norm_sub_rev] at hb
  have hp : ‖(B-D)*P‖≤(C₀*h^N)*K := by
    rw [norm_mul]
    exact mul_le_mul hb hP (norm_nonneg _) (by positivity)
  have hsum : ‖(A-Q)+(Q-B*P)+(B-D)*P‖≤(C₁+C₀*K+R)*h^N := by
    calc
      _ ≤ ‖(A-Q)+(Q-B*P)‖+‖(B-D)*P‖ := norm_add_le _ _
      _ ≤ (‖A-Q‖+‖Q-B*P‖)+‖(B-D)*P‖ := by
        exact add_le_add_right (norm_add_le _ _) _
      _ ≤ _ := by nlinarith
  calc
    _ ≤ ((C₁+C₀*K+R)*h^N)/‖D‖ := div_le_div_of_nonneg_right hsum (norm_nonneg _)
    _ ≤ ((C₁+C₀*K+R)*h^N)/μ₀ := div_le_div_of_nonneg_left (by positivity) hμ hden
    _ = _ := by ring

/-- The actual derivative with the explicit constructed quotient jet.
Analytic Fourier jet error bounds and a lower bound on the normalized
zeroth integral are the remaining quantitative inputs. -/
theorem actual_log_derivative_jet_error (M N : ℕ) (hM : 4≤M) {x e : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) (he : 0<e)
    (hMe : (M:ℝ)*e^2=1) (μ₀ C₀ C₁ K R : ℝ)
    (hμ : 0<μ₀) (hC₀ : 0≤C₀) (hC₁ : 0≤C₁) (hK : 0≤K) (hR : 0≤R)
    (hden : μ₀≤‖evenMoment (UL.Ip x) M e‖)
    (hD : ‖evenMoment (UL.Ip x) M e-(denominatorJet (UL.Ip x) N).eval ((e:ℂ)^2)‖≤C₀*(e^2)^N)
    (hA : ‖oddMoment (UL.Ip x) M e-(numeratorJet (UL.Ip x) N).eval ((e:ℂ)^2)‖≤C₁*(e^2)^N)
    (hP : ‖(quotientJet (numeratorJet (UL.Ip x) N) (denominatorJet (UL.Ip x) N) N).eval ((e:ℂ)^2)‖≤K)
    (hres : ‖(numeratorJet (UL.Ip x) N).eval ((e:ℂ)^2)-
      (denominatorJet (UL.Ip x) N).eval ((e:ℂ)^2)*
      (quotientJet (numeratorJet (UL.Ip x) N) (denominatorJet (UL.Ip x) N) N).eval ((e:ℂ)^2)‖≤R*(e^2)^N) :
    ‖((deriv (φM M) x:ℝ):ℂ)-
      ((UL.Ip x:ℂ)+(e:ℂ)^2*
      (quotientJet (numeratorJet (UL.Ip x) N) (denominatorJet (UL.Ip x) N) N).eval ((e:ℂ)^2))‖≤
      ((C₁+C₀*K+R)/μ₀)/(M:ℝ)^(N+1) := by
  obtain ⟨_,hr⟩ := normalized_log_derivative_ratio M hM hx he
  let P := (quotientJet (numeratorJet (UL.Ip x) N) (denominatorJet (UL.Ip x) N) N).eval ((e:ℂ)^2)
  have hq := quotient_residual_bound _ _ _ _ (e^2) μ₀ C₀ C₁ K R N (sq_nonneg e)
    hμ hC₀ hC₁ hK hR hden hD hA P hP hres
  have hpow : (M:ℝ)^(N+1)*(e^2)^(N+1)=1 := by rw [← mul_pow,hMe,one_pow]
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hpow' : (e^2)^(N+1)=1/(M:ℝ)^(N+1) :=
    (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact hpow)
  rw [hr]
  change ‖(UL.Ip x:ℂ)+(e:ℂ)^2*oddMoment (UL.Ip x) M e/evenMoment (UL.Ip x) M e-
    ((UL.Ip x:ℂ)+(e:ℂ)^2*P)‖≤_
  rw [show (UL.Ip x:ℂ)+(e:ℂ)^2*oddMoment (UL.Ip x) M e/evenMoment (UL.Ip x) M e-
    ((UL.Ip x:ℂ)+(e:ℂ)^2*P) =
    (e:ℂ)^2*(oddMoment (UL.Ip x) M e/evenMoment (UL.Ip x) M e-P) by ring,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  calc
    _ ≤ e^2*(((C₁+C₀*K+R)/μ₀)*(e^2)^N) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg e)
    _ = ((C₁+C₀*K+R)/μ₀)*(e^2)^(N+1) := by rw [pow_succ]; ring
    _ = _ := by rw [hpow']; ring

end EulerianBridge.Saddle.ActualLogDerivativeJet20261203
#print axioms EulerianBridge.Saddle.ActualLogDerivativeJet20261203.normalized_zero_coefficient
#print axioms EulerianBridge.Saddle.ActualLogDerivativeJet20261203.denominator_constant
#print axioms EulerianBridge.Saddle.ActualLogDerivativeJet20261203.geometric_jet
#print axioms EulerianBridge.Saddle.ActualLogDerivativeJet20261203.quotient_jet_factor
#print axioms EulerianBridge.Saddle.ActualLogDerivativeJet20261203.quotient_residual_bound
#print axioms EulerianBridge.Saddle.ActualLogDerivativeJet20261203.actual_log_derivative_jet_error
