import UniformLanczos.ResolventChainLocalization20261129
import Mathlib
noncomputable section
namespace UniformLanczos.ResolventAlgebraLocalization20261202

/-- Resolvent identity in a noncommutative operator algebra, using only
the defining one-sided inverse identities. -/
theorem inverse_difference {R : Type*} [Ring R] (A B RA RB : R)
    (hA : RA*A=1) (hB : B*RB=1) :
    RA-RB=RA*(B-A)*RB := by
  rw [mul_sub,sub_mul, mul_assoc RA B RB,hB,mul_one,hA,one_mul]

theorem perturbed_resolvent {R : Type*} [Ring R] (Z A B RA RB : R)
    (hA : RA*(Z-A)=1) (hB : (Z-B)*RB=1) :
    RA-RB=RA*(A-B)*RB := by
  have h := inverse_difference (Z-A) (Z-B) RA RB hA hB
  rw [show (Z-B)-(Z-A)=A-B by abel] at h
  exact h

/-- Ordered product: the telescoping identity does not require the
factors, or the spectral parameters, to commute. -/
def orderedProduct {R : Type*} [Ring R] (F : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => F n*orderedProduct F n

theorem orderedProduct_difference {R : Type*} [Ring R] (F G : ℕ → R) (n : ℕ) :
    orderedProduct F (n+1)-orderedProduct G (n+1) =
      F n*(orderedProduct F n-orderedProduct G n)+(F n-G n)*orderedProduct G n := by
  simp only [orderedProduct]
  noncomm_ring

theorem orderedProduct_congr {R : Type*} [Ring R] (F G : ℕ → R) (n : ℕ)
    (h : ∀ k<n,F k=G k) : orderedProduct F n=orderedProduct G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedProduct,orderedProduct,h n (by omega),ih (fun k hk => h k (by omega))]

/-- Norm propagation for a finite ordered product of resolvents, with
a distinct bound for each parameter. -/
theorem orderedProduct_norm {R : Type*} [NormedRing R] [NormOneClass R]
    (F : ℕ → R) (a : ℕ → ℝ) (ha : ∀ k,0≤a k) (h : ∀ k,‖F k‖≤a k) :
    ∀ n, ‖orderedProduct F n‖≤∏ k ∈ Finset.range n,a k := by
  intro n
  induction n with
  | zero => simp [orderedProduct]
  | succ n ih =>
    rw [orderedProduct,Finset.prod_range_succ,mul_comm]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h n) ih (norm_nonneg _) (ha n))

end UniformLanczos.ResolventAlgebraLocalization20261202
#print axioms UniformLanczos.ResolventAlgebraLocalization20261202.inverse_difference
#print axioms UniformLanczos.ResolventAlgebraLocalization20261202.perturbed_resolvent
#print axioms UniformLanczos.ResolventAlgebraLocalization20261202.orderedProduct_difference
#print axioms UniformLanczos.ResolventAlgebraLocalization20261202.orderedProduct_congr
#print axioms UniformLanczos.ResolventAlgebraLocalization20261202.orderedProduct_norm
