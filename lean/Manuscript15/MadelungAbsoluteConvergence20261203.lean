import Manuscript15.MadelungGeneralLattice20261203
import Mathlib.Algebra.Module.ZLattice.Summable

noncomputable section
open scoped BigOperators
open Module
namespace Manuscript15.MadelungAbsoluteConvergence20261203
open Manuscript15.MadelungGeneralLattice20261203

abbrev cubicLattice (n : ℕ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

def embed {n : ℕ} (k : Fin n → ℤ) : cubicLattice n :=
  ⟨fun i => (k i : ℝ), by
    apply ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ _).2
    intro i
    exact ⟨k i, by simp [Pi.basisFun_repr]⟩⟩

theorem embed_injective (n : ℕ) : Function.Injective (@embed n) := by
  intro a b h
  funext i
  have hi := congrArg (fun z : cubicLattice n => (z.val) i) h
  change (a i : ℝ) = (b i : ℝ) at hi
  exact_mod_cast hi

theorem rank_cubic (n : ℕ) : Module.finrank ℤ (cubicLattice n) = n := by
  rw [ZLattice.rank ℝ (cubicLattice n)]
  simp [Module.finrank_fintype_fun_eq_card]

theorem normSq_real {n : ℕ} (k : Fin n → ℤ) :
    (normSq k : ℝ) = ∑ i, (k i : ℝ)^2 := by
  unfold normSq
  push_cast
  rfl

theorem embed_norm_sq_le {n : ℕ} (k : Fin n → ℤ) :
    ‖embed k‖^2 ≤ (normSq k : ℝ) := by
  have hq : 0 ≤ (normSq k : ℝ) := by exact_mod_cast normSq_nonneg k
  have h : ‖(embed k).val‖ ≤ Real.sqrt (normSq k : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    change ‖(k i : ℝ)‖ ≤ Real.sqrt (normSq k : ℝ)
    have hi : (k i : ℝ)^2 ≤ (normSq k : ℝ) := by
      rw [normSq_real]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    have hs := Real.sq_sqrt hq
    by_contra! hn
    have ha : 0 < |(k i : ℝ)| - Real.sqrt (normSq k : ℝ) := by linarith
    have hb : 0 < |(k i : ℝ)| + Real.sqrt (normSq k : ℝ) := by
      linarith [Real.sqrt_nonneg (normSq k : ℝ)]
    nlinarith [mul_pos ha hb, sq_abs (k i : ℝ)]
  change ‖(embed k).val‖^2 ≤ _
  nlinarith [Real.sq_sqrt hq, norm_nonneg (embed k).val,
    Real.sqrt_nonneg (normSq k : ℝ),
    mul_nonneg (sub_nonneg.mpr h) (add_nonneg (Real.sqrt_nonneg (normSq k : ℝ)) (norm_nonneg (embed k).val))]

theorem norm_alternatingSign {n : ℕ} (k : Fin n → ℤ) :
    ‖alternatingSign k‖ = 1 := by
  unfold alternatingSign
  split_ifs <;> simp

theorem norm_latticeTerm {n : ℕ} (s : ℂ) (hs : s.re ≠ 0)
    (k : {k : Fin n → ℤ // k ≠ 0}) :
    ‖latticeTerm s k‖ = (normSq k.val : ℝ) ^ (-s.re) := by
  have hq := normSq_nonneg k.val
  have hnat : ((normSq k.val).toNat : ℤ) = normSq k.val := Int.toNat_of_nonneg hq
  have hc : ((normSq k.val).toNat : ℂ) = (normSq k.val : ℂ) := by exact_mod_cast hnat
  have hr : ((normSq k.val).toNat : ℝ) = (normSq k.val : ℝ) := by exact_mod_cast hnat
  unfold latticeTerm
  rw [norm_div, norm_alternatingSign, ← hc]
  change 1 / ‖((normSq k.val).toNat : ℂ) ^ s‖ = _
  rw [Complex.norm_natCast_cpow_of_re_ne_zero _ hs, hr, Real.rpow_neg (by exact_mod_cast hq), one_div]

/-- Absolute convergence in the exact half-plane of the original
lattice Dirichlet series. No assumption of summability is introduced. -/
theorem absolute_convergence (n : ℕ) (s : ℂ) (hs : (n : ℝ)/2 < s.re) :
    Summable (fun k : {k : Fin n → ℤ // k ≠ 0} => ‖latticeTerm s k‖) := by
  have hs0 : 0 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : -2*s.re < -(Module.finrank ℤ (cubicLattice n) : ℝ) := by
    rw [rank_cubic]
    linarith
  have hl := ZLattice.summable_norm_rpow (cubicLattice n) (-2*s.re) hpow
  let e : {k : Fin n → ℤ // k ≠ 0} → cubicLattice n := fun k => embed k.val
  have he : Function.Injective e := fun a b h => Subtype.ext (embed_injective n h)
  have hmajor := hl.comp_injective he
  apply hmajor.of_nonneg_of_le (fun k => norm_nonneg _) 
  intro k
  have hn : 0 < ‖e k‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hzero : embed (0 : Fin n → ℤ) = 0 := by
      apply Subtype.ext
      funext i
      simp [embed]
    exact k.property (embed_injective n (h.trans hzero.symm))
  rw [norm_latticeTerm s hs0.ne']
  change (normSq k.val : ℝ) ^ (-s.re) ≤ ‖e k‖ ^ (-2*s.re)
  have hle : ‖e k‖^2 ≤ (normSq k.val : ℝ) := embed_norm_sq_le k.val
  have hm := Real.rpow_le_rpow_of_nonpos (show 0 < ‖e k‖^2 by positivity)
    hle (show -s.re ≤ 0 by linarith)
  calc
    _ ≤ (‖e k‖^2) ^ (-s.re) := hm
    _ = ‖e k‖ ^ (-2*s.re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      norm_num <;> ring

theorem lattice_summable (n : ℕ) (s : ℂ) (hs : (n : ℝ)/2 < s.re) :
    Summable (latticeTerm (n := n) s) :=
  (absolute_convergence n s hs).of_norm

end Manuscript15.MadelungAbsoluteConvergence20261203

#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.embed_injective
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.rank_cubic
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.normSq_real
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.embed_norm_sq_le
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.norm_alternatingSign
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.norm_latticeTerm
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.absolute_convergence
#print axioms Manuscript15.MadelungAbsoluteConvergence20261203.lattice_summable
