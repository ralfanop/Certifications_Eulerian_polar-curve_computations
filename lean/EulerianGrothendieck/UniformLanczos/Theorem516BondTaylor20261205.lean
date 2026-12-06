import UniformLanczos.ActualJetConvolution20261205
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Finset
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
namespace UniformLanczos.Theorem516BondTaylor20261205

/-- Apply the existing Taylor theorem to the affine displacement of
one actual profile. The factor m^l is the chain-rule factor. -/
theorem scalar_bond_taylor (f : ℝ → ℝ) (a h : ℝ) (m : ℤ) (n : ℕ)
    (hh : 0 ≤ h) (hf : ContDiff ℝ (n+1:ℕ) f)
    (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ x : ℝ, |iteratedDeriv (n+1) f x| ≤ D) :
    |f (a+(m:ℝ)*h) -
      ∑ l ∈ range (n+1), h^l*((m:ℝ)^l/(l.factorial:ℝ))*
        iteratedDeriv l f a| ≤ D*h^(n+1)*W m^(n+1) := by
  let g : ℝ → ℝ := fun t => f (a+(m:ℝ)*t)
  have hg : ContDiff ℝ (n+1:ℕ) g := by
    exact hf.comp (by fun_prop)
  have hd (l : ℕ) (hl : l ≤ n+1) (t : ℝ) :
      iteratedDeriv l g t = (m:ℝ)^l*iteratedDeriv l f (a+(m:ℝ)*t) := by
    have hc : ContDiff ℝ l (fun y : ℝ => f (a+y)) :=
      (hf.of_le (by exact_mod_cast hl)).comp (by fun_prop)
    change iteratedDeriv l (fun t => (fun y : ℝ => f (a+y)) ((m:ℝ)*t)) t = _
    rw [iteratedDeriv_comp_const_mul hc,iteratedDeriv_comp_const_add]
  rcases eq_or_lt_of_le hh with he | hp
  · subst h
    simp [Finset.sum_range_succ',pow_succ]
  have hwithin (l : ℕ) (hl : l ≤ n+1) :
      iteratedDerivWithin l g (Set.Icc 0 h) 0 =
        (m:ℝ)^l*iteratedDeriv l f a := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hp)
      (hg.of_le (by exact_mod_cast hl)).contDiffAt ⟨le_rfl,hh⟩,hd l hl]
    simp
  have hpoly : taylorWithinEval g n (Set.Icc 0 h) 0 h =
      ∑ l ∈ range (n+1),h^l*((m:ℝ)^l/(l.factorial:ℝ))*iteratedDeriv l f a := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hwithin l (Nat.le_of_lt (Finset.mem_range.mp hl))]
    simp only [sub_zero,smul_eq_mul,div_eq_mul_inv]
    ring
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hp hg.contDiffOn
  rw [hpoly,hd (n+1) le_rfl] at he
  simp only [sub_zero] at he
  change |g h - _| ≤ _
  rw [he,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hh,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ((n+1).factorial:ℝ))]
  have hfct : (1:ℝ) ≤ ((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hm : |(m:ℝ)| ≤ W m := by unfold W; linarith
  have hm' := pow_le_pow_left₀ (abs_nonneg (m:ℝ)) hm (n+1)
  have hb' := hb (a+(m:ℝ)*t)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((n+1).factorial:ℝ))).2
  calc
    _ ≤ W m^(n+1)*D*h^(n+1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hm' hb' (abs_nonneg _) (pow_nonneg (zero_le_one.trans (W_ge_one m)) _))
        (pow_nonneg hh _)
    _ = D*h^(n+1)*W m^(n+1) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfct
        (mul_nonneg (mul_nonneg hD (pow_nonneg hh _))
          (pow_nonneg (zero_le_one.trans (W_ge_one m)) _))

/-- The exact triangular product is regrouped by total degree to give
the literal bondJet, without any infinite power-series assertion. -/
theorem bond_taylor_reindex (b : Profiles) (a h : ℝ) (m : ℤ) (N : ℕ) :
    (∑ k ∈ range N, h^k * ∑ l ∈ range (N-k),
      h^l*((m:ℝ)^l/(l.factorial:ℝ))*iteratedDeriv l (b k) a) =
      ∑ q ∈ range N, h^q*bondJet b a q m := by
  let s := (range N) ×ˢ (range N)
  let F : ℕ × ℕ → ℝ := fun p =>
    h^(p.1+p.2)*((m:ℝ)^p.2/(p.2.factorial:ℝ))*iteratedDeriv p.2 (b p.1) a
  have hrow (k : ℕ) (hk : k ∈ range N) :
      h^k*(∑ l ∈ range (N-k),h^l*((m:ℝ)^l/(l.factorial:ℝ))*iteratedDeriv l (b k) a) =
        ∑ l ∈ range N, if k+l<N then F (k,l) else 0 := by
    rw [Finset.mul_sum]
    have hset : (range N).filter (fun l => k+l<N) = range (N-k) := by
      ext l
      have hk' := Finset.mem_range.mp hk
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← Finset.sum_filter,hset]
    apply Finset.sum_congr rfl
    intro l hl
    dsimp [F]
    rw [pow_add]
    ring
  have hsum :
      (∑ k ∈ range N,h^k*∑ l ∈ range (N-k),
        h^l*((m:ℝ)^l/(l.factorial:ℝ))*iteratedDeriv l (b k) a) =
      ∑ p ∈ s.filter (fun p : ℕ × ℕ => p.1+p.2 ∈ range N),F p := by
    rw [Finset.sum_filter]
    unfold s
    rw [Finset.sum_product]
    simp only [Finset.mem_range]
    exact Finset.sum_congr rfl hrow
  rw [hsum,← Finset.sum_fiberwise_eq_sum_filter s (range N)
    (fun p : ℕ × ℕ => p.1+p.2) F]
  apply Finset.sum_congr rfl
  intro q hq
  have hset : s.filter (fun p : ℕ × ℕ => p.1+p.2=q) = Finset.antidiagonal q := by
    ext p
    have hq' := Finset.mem_range.mp hq
    simp only [s,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_antidiagonal]
    omega
  rw [hset,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,bondJet,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hke : k+(q-k)=q := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  dsimp [F]
  rw [hke]
  ring

/-- Uniform all-order remainder for the actual shifted finite profile.
The bound is global in the integer lattice, and uses only the ordinary
Taylor bound on the finitely many smooth extended profiles. -/
theorem literal_bond_taylor_bound (b : Profiles) (a h : ℝ) (m : ℤ) (N : ℕ)
    (hh : 0 ≤ h) (D : ℝ) (hD : 0 ≤ D)
    (hSmooth : ∀ k<N, ContDiff ℝ (N-k:ℕ) (b k))
    (hDeriv : ∀ k<N, ∀ x : ℝ, |iteratedDeriv (N-k) (b k) x| ≤ D) :
    |(∑ k ∈ range N,h^k*b k (a+(m:ℝ)*h)) -
      ∑ q ∈ range N,h^q*bondJet b a q m| ≤ (N:ℝ)*D*h^N*W m^N := by
  rw [← bond_taylor_reindex]
  simp_rw [← Finset.sum_sub_distrib,← mul_sub]
  calc
    _ ≤ ∑ k ∈ range N, |h^k*(b k (a+(m:ℝ)*h) -
        ∑ l ∈ range (N-k),h^l*((m:ℝ)^l/(l.factorial:ℝ))*iteratedDeriv l (b k) a)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (range N) (fun k => h^k*(b k (a+(m:ℝ)*h) -
          ∑ l ∈ range (N-k),h^l*((m:ℝ)^l/(l.factorial:ℝ))*iteratedDeriv l (b k) a)))
    _ ≤ ∑ _k ∈ range N,D*h^N*W m^N := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hn : N-k-1+1 = N-k := by omega
      have hs := scalar_bond_taylor (b k) a h m (N-k-1) hh
        (by simpa only [hn] using hSmooth k hk') D hD
        (by simpa only [hn] using hDeriv k hk')
      rw [hn] at hs
      rw [abs_mul,abs_pow,abs_of_nonneg hh]
      calc
        _ ≤ h^k*(D*h^(N-k)*W m^(N-k)) :=
          mul_le_mul_of_nonneg_left hs (pow_nonneg hh _)
        _ = D*h^N*W m^(N-k) := by
          calc
            _ = D*(h^k*h^(N-k))*W m^(N-k) := by ring
            _ = _ := by rw [← pow_add,Nat.add_sub_of_le hk'.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (W_ge_one m) (by omega)) (by positivity)
    _ = _ := by simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul] <;> ring

end UniformLanczos.Theorem516BondTaylor20261205
#print axioms UniformLanczos.Theorem516BondTaylor20261205.scalar_bond_taylor
#print axioms UniformLanczos.Theorem516BondTaylor20261205.bond_taylor_reindex
#print axioms UniformLanczos.Theorem516BondTaylor20261205.literal_bond_taylor_bound
