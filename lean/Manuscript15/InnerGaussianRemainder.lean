import Mathlib
import Manuscript15.OptimalRemainder30
import Manuscript15.NormalizedGaussianMoments
import Manuscript15.SincExterior
import Manuscript15.PositivePowerTruncation

noncomputable section
open Finset Set MeasureTheory
open Manuscript15.PositivePowerTruncation

namespace Manuscript15.InnerGaussianRemainder

def f (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n, a n*t^n

def truncPower (a : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ range (30+k), powerCoeff a k n*t^n

def delta (a : ℕ → ℝ) (U : ℝ) (k : ℕ) : ℝ :=
  U^k-∑ n ∈ range (30+k), powerCoeff a k n

def truncExp (a : ℕ → ℝ) (M t : ℝ) : ℝ :=
  ∑ k ∈ range 30, (-M)^k/(k.factorial:ℝ)*truncPower a k t

/-- No power below degree 2k occurs in the actual kth Cauchy power. -/
theorem powerCoeff_low (a : ℕ → ℝ) (h0 : a 0=0) (h1 : a 1=0)
    (k n : ℕ) (hn : n<2*k) : powerCoeff a k n=0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [powerCoeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : i<2*k
    · rw [ih i h, zero_mul]
    · have hh : n-i=0 ∨ n-i=1 := by omega
      rcases hh with h'|h' <;> simp [h',h0,h1]

theorem truncPower30_zero (a : ℕ → ℝ) (h0 : a 0=0) (h1 : a 1=0) (t : ℝ) :
    truncPower a 30 t=0 := by
  unfold truncPower
  apply Finset.sum_eq_zero
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [powerCoeff_low a h0 h1 30 n (by omega : n<2*30), zero_mul]

theorem delta_nonneg (a : ℕ → ℝ) (ha : ∀ n,0≤a n) (hs : Summable a)
    (U : ℝ) (hU : (∑' n, a n)≤U) (k : ℕ) : 0≤delta a U k := by
  have h := (order30_power_tail a ha hs 1 U (by norm_num) (by norm_num) hU k).1
  have h' := (order30_power_tail a ha hs 1 U (by norm_num) (by norm_num) hU k).2
  simp [delta] at *
  linarith

/-- The actual Taylor polynomial error and positive-power truncation error combined. -/
theorem inner_pointwise (a : ℕ → ℝ) (ha : ∀ n,0≤a n) (hs : Summable a)
    (h0 : a 0=0) (h1 : a 1=0) (U M t : ℝ)
    (hU : (∑' n,a n)≤U) (hM : 0≤M) (ht : 0≤t) (ht1 : t≤1) :
    |Real.exp (-M*f a t)-truncExp a M t| ≤
      ∑ k ∈ range 31, M^k/(k.factorial:ℝ)*delta a U k*t^(30+k) := by
  have hf : 0≤f a t := tsum_nonneg fun n => mul_nonneg (ha n) (pow_nonneg ht _)
  have hT := Manuscript15.OptimalRemainder30.negExp_taylor30 (M*f a t)
    (mul_nonneg hM hf)
  have hpoly : Manuscript15.OptimalRemainder30.negExpPolynomial 29 (M*f a t) =
      ∑ k ∈ range 30, (-M)^k/(k.factorial:ℝ)*(f a t)^k := by
    unfold Manuscript15.OptimalRemainder30.negExpPolynomial
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow, neg_pow]
    ring
  rw [hpoly, mul_pow] at hT
  have h30 := (order30_power_tail a ha hs t U ht ht1 hU 30).2
  change (f a t)^30-truncPower a 30 t ≤ t^(30+30)*delta a U 30 at h30
  rw [truncPower30_zero a h0 h1 t, sub_zero] at h30
  have h30' : M^30*(f a t)^30/(Nat.factorial 30:ℝ) ≤
      M^30/(Nat.factorial 30:ℝ)*delta a U 30*t^(30+30) := by
    have h := mul_le_mul_of_nonneg_left h30
      (show 0≤M^30/(Nat.factorial 30:ℝ) by positivity)
    calc
      _ = M^30/(Nat.factorial 30:ℝ)*(f a t)^30 := by ring
      _ ≤ _ := by convert h using 1 <;> ring
  have hP :
      |(∑ k ∈ range 30, (-M)^k/(k.factorial:ℝ)*(f a t)^k)-
          truncExp a M t| ≤
      ∑ k ∈ range 30,M^k/(k.factorial:ℝ)*delta a U k*t^(30+k) := by
    unfold truncExp
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    have h := order30_power_tail a ha hs t U ht ht1 hU k
    change 0≤(f a t)^k-truncPower a k t ∧
      (f a t)^k-truncPower a k t≤t^(30+k)*delta a U k at h
    rw [← mul_sub, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hM,
      Nat.abs_cast, abs_of_nonneg h.1]
    calc
      M^k/(k.factorial:ℝ)*((f a t)^k-truncPower a k t) ≤
        M^k/(k.factorial:ℝ)*(t^(30+k)*delta a U k) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
      _ = _ := by ring
  have h := (abs_add_le (Real.exp (-M*f a t)-
      ∑ k ∈ range 30,(-M)^k/(k.factorial:ℝ)*(f a t)^k)
      ((∑ k ∈ range 30,(-M)^k/(k.factorial:ℝ)*(f a t)^k)-truncExp a M t))
  have he : Real.exp (-M*f a t)-truncExp a M t =
      (Real.exp (-M*f a t)-∑ k ∈ range 30,(-M)^k/(k.factorial:ℝ)*(f a t)^k)+
      ((∑ k ∈ range 30,(-M)^k/(k.factorial:ℝ)*(f a t)^k)-truncExp a M t) := by ring
  rw [he]
  refine h.trans ?_
  rw [show -(M*f a t) = -M*f a t by ring] at hT
  have hh := add_le_add (hT.trans h30') hP
  rw [show (31:ℕ)=30+1 by rfl,
    Finset.sum_range_succ (f := fun k => M^k/(k.factorial:ℝ)*delta a U k*t^(30+k)) 30]
  linarith

def weight (a : ℕ → ℝ) (U M : ℝ) (k : ℕ) : ℝ :=
  M^k/(k.factorial:ℝ)*delta a U k

def A (a : ℕ → ℝ) (U : ℝ) : ℝ :=
  ∑ k ∈ range 31, delta a U k*6^(30+k)*
    Manuscript15.NormalizedGaussianMoments.G (30+k)/(k.factorial:ℝ)

def err (a : ℕ → ℝ) (M u : ℝ) : ℝ :=
  u^2*Real.exp (-M*u^2/6)*
    |Real.exp (-M*f a (u^2))-truncExp a M (u^2)|

theorem err_le_kernel (a : ℕ → ℝ) (ha : ∀ n,0≤a n) (hs : Summable a)
    (h0 : a 0=0) (h1 : a 1=0) (U M u : ℝ)
    (hU : (∑' n,a n)≤U) (hM : 0≤M) (hu : 0≤u) (hu1 : u≤1) :
    err a M u ≤ ∑ k ∈ range 31, weight a U M k*
      Manuscript15.SincExterior.gaussianKernel (M/6) (30+k) u := by
  have hu2 : u^2≤1 := by nlinarith
  have hh := inner_pointwise a ha hs h0 h1 U M (u^2) hU hM (sq_nonneg u) hu2
  unfold err
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro k hk
  unfold weight Manuscript15.SincExterior.gaussianKernel
  rw [← pow_mul, pow_add]
  ring_nf

/-- Integrate the actual positive error over the inner interval, without assuming
integrability of the unexpanded difference. The dominating Gaussian kernels are integrable. -/
theorem inner_integral_bound (a : ℕ → ℝ) (ha : ∀ n,0≤a n) (hs : Summable a)
    (h0 : a 0=0) (h1 : a 1=0) (U M : ℝ)
    (hU : (∑' n,a n)≤U) (hM : 0<M) :
    (∫ u : ℝ in Ioo 0 1, err a M u) ≤
      Manuscript15.NormalizedGaussianMoments.moment (M/6) 0 / M^30 * A a U := by
  let K : ℕ → ℝ → ℝ := fun k u => weight a U M k*
    Manuscript15.SincExterior.gaussianKernel (M/6) (30+k) u
  have hI (k : ℕ) : IntegrableOn (K k) (Ioi 0) := by
    exact (Manuscript15.SincExterior.gaussianKernel_integrable
      (M/6) (by positivity) (30+k)).const_mul _
  have hsum : IntegrableOn (fun u => ∑ k ∈ range 31, K k u) (Ioi 0) :=
    integrable_finset_sum _ (fun k _ => hI k)
  have hsub : Ioo (0:ℝ) 1 ⊆ Ioi 0 := fun u hu => hu.1
  have hnon (u : ℝ) : 0≤∑ k ∈ range 31, K k u := by
    apply Finset.sum_nonneg
    intro k hk
    dsimp [K,weight,Manuscript15.SincExterior.gaussianKernel]
    have hd := delta_nonneg a ha hs U hU k
    have hu : 0≤u^(2*(30+k)+2) := by
      rw [show 2*(30+k)+2=(30+k+1)*2 by omega, pow_mul]
      positivity
    positivity
  calc
    (∫ u : ℝ in Ioo 0 1, err a M u) ≤
        ∫ u : ℝ in Ioo 0 1, ∑ k ∈ range 31, K k u := by
      apply setIntegral_mono_of_nonneg
      · intro u hu
        unfold err
        positivity
      · intro u hu
        exact err_le_kernel a ha hs h0 h1 U M u hU hM.le hu.1.le hu.2.le
      · exact hsum.mono_set hsub
    _ ≤ ∫ u : ℝ in Ioi 0, ∑ k ∈ range 31, K k u := by
      exact setIntegral_mono_set hsum (ae_of_all _ hnon) (ae_of_all _ hsub)
    _ = ∑ k ∈ range 31, ∫ u : ℝ in Ioi 0, K k u := by
      exact integral_finset_sum _ (fun k _ => hI k)
    _ = _ := by
      unfold A
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [K]
      rw [integral_const_mul]
      change weight a U M k*Manuscript15.NormalizedGaussianMoments.moment (M/6) (30+k) = _
      have hpos := Manuscript15.NormalizedGaussianMoments.moment_pos (M/6) (by positivity) 0
      have hm := (div_eq_iff (ne_of_gt hpos)).mp
        (Manuscript15.NormalizedGaussianMoments.moment_M M hM (30+k))
      rw [hm, pow_add]
      unfold weight
      field_simp [ne_of_gt hM]
      <;> ring

end Manuscript15.InnerGaussianRemainder

#print axioms Manuscript15.InnerGaussianRemainder.powerCoeff_low
#print axioms Manuscript15.InnerGaussianRemainder.truncPower30_zero
#print axioms Manuscript15.InnerGaussianRemainder.delta_nonneg
#print axioms Manuscript15.InnerGaussianRemainder.inner_pointwise
#print axioms Manuscript15.InnerGaussianRemainder.err_le_kernel
#print axioms Manuscript15.InnerGaussianRemainder.inner_integral_bound
