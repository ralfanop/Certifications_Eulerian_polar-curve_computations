import Mathlib
import Manuscript15.NormalizedGaussianMoments
import Manuscript15.SincExterior
import Manuscript15.LogSincSeries

noncomputable section
open Set MeasureTheory
open Manuscript15.NormalizedGaussianMoments
open Manuscript15.SincExterior

namespace Manuscript15.NormalizedExterior

def D (M : ℝ) : ℝ := moment (M/6) 0

theorem D_pos (M : ℝ) (hM : 0<M) : 0<D M :=
  moment_pos (M/6) (by positivity) 0

theorem D_formula (M : ℝ) (hM : 0<M) :
    D M = (6/M)^(3/2:ℝ)*Real.sqrt Real.pi/4 := by
  unfold D
  rw [moment_gamma (M/6) (by positivity) 0]
  simp only [Nat.cast_zero, zero_add]
  rw [show (1:ℝ)/(M/6)=6/M by ring,
    show (3/2:ℝ)=1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [show (1/2+1:ℝ)=3/2 by norm_num]
  ring

/-- Half-scale moment factor, for every polynomial degree. -/
theorem moment_half (b : ℝ) (hb : 0<b) (r : ℕ) :
    moment (b/2) r = (2:ℝ)^((r:ℝ)+3/2)*moment b r := by
  rw [moment_gamma (b/2) (by positivity), moment_gamma b hb]
  rw [show (1:ℝ)/(b/2)=2*(1/b) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : 0≤1/b)]
  ring

theorem normalized_gaussian_tail (b : ℝ) (hb : 0<b) (r : ℕ) :
    (∫ u : ℝ in Ioi 1, gaussianKernel b r u) ≤
      Real.exp (-b/2)*2^(r+2)*moment b r := by
  have h := gaussian_exterior b hb r
  change (∫ u : ℝ in Ioi 1, gaussianKernel b r u) ≤
    Real.exp (-b/2)*moment (b/2) r at h
  rw [moment_half b hb r] at h
  have hpow : (2:ℝ)^((r:ℝ)+3/2) ≤ 2^(r+2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  refine h.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) (moment_pos b hb r).le

/-- First-lobe contribution to the additive constant 5 of the certificate. -/
theorem first_lobe (M : ℕ) (hM : 0<M) :
    (∫ u : ℝ in Ioo 1 Real.pi, u^2*(Real.sinc u)^M) ≤
      4*Real.exp (-(M:ℝ)/12)*D M := by
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hb : 0<(M:ℝ)/6 := by positivity
  have hsub : Ioo (1:ℝ) Real.pi ⊆ Ioi 1 := fun u hu => hu.1
  have hpos : ∀ u : ℝ, 0≤gaussianKernel ((M:ℝ)/6) 0 u := by
    intro u
    unfold gaussianKernel
    norm_num
    positivity
  have hI : IntegrableOn (gaussianKernel ((M:ℝ)/6) 0) (Ioi 1) :=
    (gaussianKernel_integrable _ hb 0).mono_set
      (fun u hu => lt_trans (by norm_num : (0:ℝ)<1) hu)
  calc
    (∫ u : ℝ in Ioo 1 Real.pi, u^2*(Real.sinc u)^M) ≤
      ∫ u : ℝ in Ioo 1 Real.pi, gaussianKernel ((M:ℝ)/6) 0 u := by
      apply setIntegral_mono_of_nonneg
      · intro u hu
        have hu0 : 0<u := lt_trans (by norm_num : (0:ℝ)<1) hu.1
        have hs : 0<Real.sinc u := Real.sinc_pos (by rw [abs_of_pos hu0]; exact hu.2)
        positivity
      · intro u hu
        have hu0 : 0<u := lt_trans (by norm_num : (0:ℝ)<1) hu.1
        have hs : 0<Real.sinc u := Real.sinc_pos (by rw [abs_of_pos hu0]; exact hu.2)
        have h := pow_le_pow_left₀ hs.le
          (Manuscript15.LogSinc.sinc_le_gaussian u hu0 hu.2) M
        rw [← Real.exp_nat_mul] at h
        unfold gaussianKernel
        norm_num
        rw [show -((M:ℝ)/6*u^2) = (M:ℝ)*(-u^2/6) by ring]
        exact mul_le_mul_of_nonneg_left h (sq_nonneg u)
      · exact hI.mono_set hsub
    _ ≤ ∫ u : ℝ in Ioi 1, gaussianKernel ((M:ℝ)/6) 0 u :=
      setIntegral_mono_set hI (ae_of_all _ hpos) (ae_of_all _ hsub)
    _ ≤ _ := by
      have h := normalized_gaussian_tail ((M:ℝ)/6) hb 0
      unfold D
      norm_num at h
      rw [show -((M:ℝ)/6)/2 = -(M:ℝ)/12 by ring] at h
      convert h using 1 <;> ring

/-- A deliberately weaker denominator bound (M² rather than M^(3/2)) suffices. -/
theorem D_mul_sq_ge_one (M : ℝ) (hM : 2048≤M) : 1≤D M*M^2 := by
  have hp : 0<M := by linarith
  have hz : 0<6/M := by positivity
  have h1 : 1≤Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have h2 : (6/M)^ (2:ℝ) ≤ (6/M)^(3/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hz (by
      apply (div_le_one hp).2
      linarith) (by norm_num)
  rw [Real.rpow_two] at h2
  rw [D_formula M hp]
  have h3 : (6/M)^2 ≤ (6/M)^(3/2:ℝ)*Real.sqrt Real.pi :=
    h2.trans (le_mul_of_one_le_right (by positivity) h1)
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg M)
  have h5 : (6/M)^2*M^2=36 := by
    field_simp [ne_of_gt hp]
    <;> ring
  rw [h5] at h4
  linarith

/-- Uniform far-tail bound of the literal certificate. -/
theorem far_tail (M : ℕ) (hM : 2048≤M) (he : Even M) :
    (∫ u : ℝ in Ioi Real.pi, u^2*(Real.sinc u)^M) ≤
      Real.exp (-(M:ℝ)/12)*D M := by
  have hm : (2048:ℝ)≤M := by exact_mod_cast hM
  have hp : (0:ℝ)<M := by linarith
  have hd : 0<(M:ℝ)-3 := by linarith
  have hpi : Real.pi^((3:ℝ)-M) ≤ Real.exp (3-(M:ℝ)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans Real.pi_gt_three.le)
      (show (3:ℝ)-M≤0 by linarith)
    simpa only [Real.exp_one_rpow] using hh
  have hrat : (M:ℝ)^2/((M:ℝ)-3) ≤ 2*M := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hp.le (show 0≤(M:ℝ)-6 by linarith)]
  have hex : 54*(M:ℝ) ≤ Real.exp (11*(M:ℝ)/12) := by
    have h := Real.pow_div_factorial_le_exp (11*(M:ℝ)/12)
      (by positivity) 2
    norm_num at h
    have h' : 54*(M:ℝ) ≤ (11*(M:ℝ)/12)^2/2 := by
      nlinarith [mul_nonneg hp.le (show 0≤(M:ℝ)-2048 by linarith)]
    exact h'.trans h
  have hex3 : Real.exp 3 ≤ 27 := by
    rw [show (3:ℝ)=((3:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans_eq (by norm_num)
  have hsmall : 2*(M:ℝ)*Real.exp (3-(M:ℝ)) ≤ Real.exp (-(M:ℝ)/12) := by
    rw [sub_eq_add_neg,Real.exp_add,show -(M:ℝ)/12=11*(M:ℝ)/12+ -(M:ℝ) by ring,
      Real.exp_add]
    rw [show 2*((M:ℝ)*(Real.exp 3*Real.exp (-(M:ℝ)))) = (2*(M:ℝ)*Real.exp 3)*Real.exp (-(M:ℝ)) by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hex3 (by positivity)).trans (by convert hex using 1 <;> ring)
  have hD := D_mul_sq_ge_one (M:ℝ) hm
  have hI := sinc_even_exterior M (by omega) he
  calc
    (∫ u : ℝ in Ioi Real.pi, u^2*(Real.sinc u)^M) ≤
      Real.exp (3-(M:ℝ))/((M:ℝ)-3) :=
      hI.trans (div_le_div_of_nonneg_right hpi hd.le)
    _ ≤ (Real.exp (3-(M:ℝ))/((M:ℝ)-3))*(D M*(M:ℝ)^2) :=
      le_mul_of_one_le_right (by positivity) hD
    _ = (Real.exp (3-(M:ℝ))*((M:ℝ)^2/((M:ℝ)-3)))*D M := by ring
    _ ≤ (Real.exp (3-(M:ℝ))*(2*M))*D M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le)
        (D_pos _ hp).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (D_pos _ hp).le
      simpa [mul_comm] using hsmall

end Manuscript15.NormalizedExterior

#print axioms Manuscript15.NormalizedExterior.D_pos
#print axioms Manuscript15.NormalizedExterior.D_formula
#print axioms Manuscript15.NormalizedExterior.moment_half
#print axioms Manuscript15.NormalizedExterior.normalized_gaussian_tail
#print axioms Manuscript15.NormalizedExterior.first_lobe
#print axioms Manuscript15.NormalizedExterior.D_mul_sq_ge_one
#print axioms Manuscript15.NormalizedExterior.far_tail
