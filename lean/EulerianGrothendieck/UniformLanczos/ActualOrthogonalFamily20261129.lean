import UniformLanczos.FreudActualParts20261129
import UniformLanczos.Theorem59
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
open UniformLanczos.FreudActualParts20261129 UniformLanczos.Theorem59
namespace UniformLanczos.ActualOrthogonalFamily20261129

theorem eval_weight_integrable (M : ℕ) (hM : 4 ≤ M) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * gM M x) := by
  apply continuous_supported_integrable
  · exact p.continuous.mul (actual_gM_continuous (by omega : 3 ≤ M))
  · intro x hx
    rw [actual_gM_zero_closed_outside (by omega : 3 ≤ M) hx.le,mul_zero]

def momentFunctional (M : ℕ) (hM : 4 ≤ M) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x : ℝ, p.eval x * gM M x
  map_add' p q := by
    simp only [Polynomial.eval_add,add_mul]
    exact integral_add (eval_weight_integrable M hM p) (eval_weight_integrable M hM q)
  map_smul' c p := by
    simp only [Polynomial.eval_smul,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_assoc]
    exact integral_const_mul _ _

/-- A nonzero polynomial cannot vanish on the open interval carrying
the strictly positive density. Uses the finite root bound. -/
theorem interior_nonroot (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ x ∈ Ioo (-(1/2:ℝ)) (1/2), p.eval x ≠ 0 := by
  by_contra! h
  let n := p.natDegree+1
  let f : Fin n → ℝ := fun i => (i.val:ℝ)/(2*(n:ℝ))
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he : (i.val:ℝ) = (j.val:ℝ) := by
      apply (div_left_inj' (show 2*(n:ℝ) ≠ 0 by positivity)).mp
      exact hij
    exact_mod_cast he
  have hev (i : Fin n) : p.eval (f i) = 0 := by
    apply h
    have hi : (i.val:ℝ) < (n:ℝ) := by exact_mod_cast i.isLt
    have hf0 : 0 ≤ f i := by dsimp [f]; positivity
    refine ⟨lt_of_lt_of_le (by norm_num : -(1/2:ℝ) < 0) hf0,?_⟩
    dsimp [f]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))).2
    linarith
  exact hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj hev (by simp [n]))

theorem moment_square_pos (M : ℕ) (hM : 4 ≤ M) (p : ℝ[X]) (hp : p ≠ 0) :
    0 < momentFunctional M hM (p*p) := by
  obtain ⟨x,hx,hpx⟩ := interior_nonroot p hp
  change 0 < ∫ y : ℝ, (p*p).eval y*gM M y
  apply integral_pos_of_integrable_nonneg_nonzero
    ((p*p).continuous.mul (actual_gM_continuous (by omega : 3 ≤ M)))
    (eval_weight_integrable M hM (p*p))
  · intro y
    change 0 ≤ (p*p).eval y*gM M y
    rw [Polynomial.eval_mul]
    exact mul_nonneg (mul_self_nonneg _) (actual_gM_nonneg M y)
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero (mul_ne_zero hpx hpx) (weight_pos hM hx).ne'

/-- Monic Gram-Schmidt, defined for every natural degree. Its only
denominators are squared norms under the actual moment functional. -/
def family (L : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) : ℝ[X] :=
  X^n - ∑ i : Fin n, (L (X^n * family L i.val) / L (family L i.val * family L i.val)) • family L i.val
termination_by n
decreasing_by all_goals omega

theorem family_degree_monic (L : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) :
    (family L n).natDegree = n ∧ (family L n).Monic := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      rw [family]
      simp
    let Q : ℝ[X] := ∑ i : Fin n,
      (L (X^n * family L i.val)/L (family L i.val*family L i.val)) • family L i.val
    have hQ : Q.natDegree ≤ n-1 := by
      dsimp [Q]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _
      exact (Polynomial.natDegree_smul_le _ _).trans (by rw [(ih i.val i.isLt).1]; omega)
    have hlt : Q.natDegree < (X^n:ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      omega
    rw [family]
    change (X^n-Q).natDegree = n ∧ (X^n-Q).Monic
    exact ⟨(Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow n),
      (Polynomial.monic_X_pow n).sub_of_left (Polynomial.degree_lt_degree hlt)⟩

theorem family_orthogonal (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) :
    ∀ n j : ℕ, j < n → L (family L n * family L j) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    have hnn : L (family L j*family L j) ≠ 0 :=
      (hpos _ (family_degree_monic L j).2.ne_zero).ne'
    let f : Fin n → ℝ := fun i =>
      (L (X^n*family L i.val)/L (family L i.val*family L i.val)) *
        L (family L i.val*family L j)
    have hzero : ∀ i : Fin n, i ≠ ⟨j,hj⟩ → f i = 0 := by
      intro i hi
      have hij : i.val ≠ j := fun e => hi (Fin.ext e)
      have ho : L (family L i.val*family L j) = 0 := by
        rcases lt_or_gt_of_ne hij with h|h
        · rw [mul_comm]
          exact ih j hj i.val h
        · exact ih i.val i.isLt j h
      simp [f,ho]
    have hsum : ∑ i : Fin n, f i = f ⟨j,hj⟩ := by
      apply Finset.sum_eq_single
      · intro i _ hi
        exact hzero i hi
      · simp
    conv_lhs => rw [family]
    simp only [sub_mul,map_sub,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    change L (X^n*family L j) - ∑ i : Fin n, f i = 0
    rw [hsum]
    dsimp [f]
    field_simp <;> ring

theorem actual_family_orthonormal_data (M : ℕ) (hM : 4 ≤ M) :
    ∃ P : ℕ → ℝ[X], (∀ i, (P i).natDegree = i) ∧
      (∀ i, (P i).Monic) ∧
      (∀ i j, i ≠ j → momentFunctional M hM (P i*P j) = 0) ∧
      (∀ i, 0 < momentFunctional M hM (P i*P i)) := by
  let L := momentFunctional M hM
  refine ⟨family L,fun i => (family_degree_monic L i).1,
    fun i => (family_degree_monic L i).2,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · rw [mul_comm]
      exact family_orthogonal L (moment_square_pos M hM) j i h
    · exact family_orthogonal L (moment_square_pos M hM) i j h
  · intro i
    exact moment_square_pos M hM _ (family_degree_monic L i).2.ne_zero

theorem actual_hankel_norm_ratio (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    let L := momentFunctional M hM
    let P := family L
    recSq (fun k => L (X^k)) n =
      L (P (n+1)*P (n+1))/L (P n*P n) := by
  dsimp only
  apply recSq_eq_norm_ratio
  · intro i
    exact (family_degree_monic _ i).1
  · intro i
    exact (family_degree_monic _ i).2
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · rw [mul_comm]
      exact family_orthogonal _ (moment_square_pos M hM) j i h
    · exact family_orthogonal _ (moment_square_pos M hM) i j h
  · intro i
    exact moment_square_pos M hM _ (family_degree_monic _ i).2.ne_zero

end UniformLanczos.ActualOrthogonalFamily20261129
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.eval_weight_integrable
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.interior_nonroot
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.moment_square_pos
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.family_degree_monic
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.family_orthogonal
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.actual_family_orthonormal_data
#print axioms UniformLanczos.ActualOrthogonalFamily20261129.actual_hankel_norm_ratio
