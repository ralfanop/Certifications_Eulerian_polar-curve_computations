import UniformLanczos.ActualOrthogonalFamily20261129
import UniformLanczos.Rate514ConcreteBridge

noncomputable section
open Polynomial MeasureTheory Set Finset
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 UniformLanczos.Theorem59
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.ActualOrthogonalJacobi20261130

theorem monomial_orthogonal (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hp : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) {j n : ℕ} (hj : j < n) :
    L (X^j * family L n) = 0 := by
  have he : (X^j : ℝ[X]) = family L j +
      ∑ i : Fin j, (L (X^j*family L i.val)/L (family L i.val*family L i.val)) • family L i.val := by
    conv_rhs => lhs; rw [family]
    abel
  rw [he,add_mul,map_add]
  have h0 : L (family L j*family L n) = 0 := by
    rw [mul_comm]
    exact family_orthogonal L hp n j hj
  rw [h0,zero_add,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [smul_mul_assoc,map_smul,mul_comm (family L i.val) (family L n),
    family_orthogonal L hp n i.val (i.isLt.trans hj),smul_zero]

theorem lower_degree_orthogonal (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hp : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) (q : ℝ[X]) (n : ℕ)
    (hq : q.natDegree < n) : L (q*family L n) = 0 := by
  rw [gram_polynomial_sum q hq,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Polynomial.smul_eq_C_mul,smul_mul_assoc,map_smul,
    monomial_orthogonal L hp i.isLt,smul_zero]

theorem multiplication_offband (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hp : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) (i j : ℕ)
    (h : i+1 < j) : L (X*family L i*family L j) = 0 := by
  apply lower_degree_orthogonal L hp
  have hd := Polynomial.natDegree_mul_le (p := (X:ℝ[X])) (q := family L i)
  rw [Polynomial.natDegree_X,(family_degree_monic L i).1] at hd
  omega

theorem multiplication_adjacent (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hp : ∀ p : ℝ[X], p ≠ 0 → 0 < L (p*p)) (n : ℕ) :
    L (X*family L n*family L (n+1)) =
      L (family L (n+1)*family L (n+1)) := by
  let P := X*family L n
  let Q := family L (n+1)
  have hP : P.Monic := Polynomial.monic_X.mul (family_degree_monic L n).2
  have hQ : Q.Monic := (family_degree_monic L (n+1)).2
  have hdP : P.natDegree = n+1 := by
    dsimp [P]
    rw [Polynomial.monic_X.natDegree_mul (family_degree_monic L n).2,
      Polynomial.natDegree_X,(family_degree_monic L n).1]
    omega
  have hdQ : Q.natDegree = n+1 := (family_degree_monic L (n+1)).1
  have hd : P.degree = Q.degree := by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero,Polynomial.degree_eq_natDegree hQ.ne_zero,hdP,hdQ]
  have hlc : P.leadingCoeff = Q.leadingCoeff := by rw [hP.leadingCoeff,hQ.leadingCoeff]
  have ho : L ((P-Q)*Q) = 0 := by
    by_cases he : P-Q = 0
    · simp [he]
    · apply lower_degree_orthogonal L hp
      apply (Polynomial.natDegree_lt_iff_degree_lt he).2
      have h := Polynomial.degree_sub_lt hd hP.ne_zero hlc
      rwa [Polynomial.degree_eq_natDegree hP.ne_zero,hdP] at h
  rw [sub_mul,map_sub] at ho
  exact sub_eq_zero.mp ho

/-- Exact scaling of the actual B-spline moments, by a change of variables
on the entire real line. -/
theorem actual_moment_scale (M : ℕ) (hM : 4 ≤ M) (k : ℕ) :
    momentFunctional M hM (X^k) = (M:ℝ)⁻¹^k*wMoment M k := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  change (∫ x : ℝ, (X^k:ℝ[X]).eval x*gM M x) = _
  simp only [Polynomial.eval_pow,Polynomial.eval_X]
  have hpt (x : ℝ) : x^k*gM M x =
      ((M:ℝ)⁻¹^k*(M:ℝ))*(((M:ℝ)*x)^k*w M ((M:ℝ)*x)) := by
    have hck : (M:ℝ)⁻¹^k*(M:ℝ)^k = 1 := by
      rw [← mul_pow,inv_mul_cancel₀ hm.ne',one_pow]
    unfold gM
    rw [mul_pow]
    calc
      _ = ((M:ℝ)⁻¹^k*(M:ℝ)^k)*((M:ℝ)*(x^k*w M ((M:ℝ)*x))) := by rw [hck]; ring
      _ = _ := by ring
  simp_rw [hpt]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x : ℝ => x^k*w M x) (M:ℝ),
    smul_eq_mul,abs_of_pos (inv_pos.mpr hm)]
  unfold wMoment
  rw [mul_assoc,← mul_assoc (M:ℝ),mul_inv_cancel₀ hm.ne',one_mul]

def P (M : ℕ) (hM : 4 ≤ M) (n : ℕ) : ℝ[X] :=
  family (momentFunctional M hM) n

def normSq (M : ℕ) (hM : 4 ≤ M) (n : ℕ) : ℝ :=
  momentFunctional M hM (P M hM n*P M hM n)

theorem normSq_pos (M : ℕ) (hM : 4 ≤ M) (n : ℕ) : 0 < normSq M hM n :=
  moment_square_pos M hM _ (family_degree_monic _ n).2.ne_zero

theorem actual_beta_ratio (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    betaM M (n+1)/(M:ℝ)^2 = normSq M hM (n+1)/normSq M hM n := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have h := actual_hankel_norm_ratio M hM n
  dsimp only at h
  have he : (fun k => momentFunctional M hM (X^k)) =
      (fun k => (M:ℝ)⁻¹^k*wMoment M k) := funext (actual_moment_scale M hM)
  rw [he,recSq_scale (inv_ne_zero hm)] at h
  change _ = normSq M hM (n+1)/normSq M hM n at h
  unfold betaM
  rw [Nat.add_sub_cancel]
  rw [← h]
  rw [div_eq_mul_inv,inv_pow,mul_comm]

def normalized (M : ℕ) (hM : 4 ≤ M) (n : ℕ) : ℝ[X] :=
  (Real.sqrt (normSq M hM n))⁻¹ • P M hM n

theorem normalized_norm (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    momentFunctional M hM (normalized M hM n*normalized M hM n) = 1 := by
  have hp := normSq_pos M hM n
  have hs := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.2 hp).ne'
  unfold normalized
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul]
  change (Real.sqrt (normSq M hM n))⁻¹ *
    ((Real.sqrt (normSq M hM n))⁻¹ * normSq M hM n) = 1
  field_simp
  nlinarith

theorem normalized_offband (M : ℕ) (hM : 4 ≤ M) (i j : ℕ) (hij : i+1 < j) :
    momentFunctional M hM (X*normalized M hM i*normalized M hM j) = 0 := by
  unfold normalized P
  simp only [mul_smul_comm,smul_mul_assoc,map_smul]
  rw [multiplication_offband _ (moment_square_pos M hM) i j hij]
  simp

/-- The actual adjacent matrix element of multiplication by x is the
positive square root of the literal Hankel recurrence coefficient. -/
theorem normalized_adjacent (M : ℕ) (hM : 4 ≤ M) (n : ℕ) :
    momentFunctional M hM (X*normalized M hM n*normalized M hM (n+1)) =
      actualBond M ((n:ℤ)+1) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h0 := normSq_pos M hM n
  have h1 := normSq_pos M hM (n+1)
  have hs0 := Real.sq_sqrt h0.le
  have hs1 := Real.sq_sqrt h1.le
  have hp0 := Real.sqrt_pos.2 h0
  have hp1 := Real.sqrt_pos.2 h1
  have hr := actual_beta_ratio M hM n
  have hβ : 0 < betaM M (n+1) := by
    have hh : 0 < betaM M (n+1)/(M:ℝ)^2 := by rw [hr]; positivity
    have he := (lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp hh
    simpa only [zero_mul] using he
  have hb : Real.sqrt (betaM M (n+1))/(M:ℝ) =
      Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n) := by
    have he : (Real.sqrt (betaM M (n+1))/(M:ℝ))^2 =
        (Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n))^2 := by
      rw [div_pow,div_pow,Real.sq_sqrt hβ.le,hs0,hs1,hr]
    have hleft : 0 ≤ Real.sqrt (betaM M (n+1))/(M:ℝ) := by positivity
    have hright : 0 ≤ Real.sqrt (normSq M hM (n+1))/Real.sqrt (normSq M hM n) := by positivity
    nlinarith
  have hi : (0:ℤ) < (n:ℤ)+1 := by omega
  have hnat : ((n:ℤ)+1).toNat = n+1 := by omega
  rw [actualBond,if_pos hi,hnat,hb]
  unfold normalized P
  simp only [mul_smul_comm,smul_mul_assoc,map_smul]
  rw [multiplication_adjacent _ (moment_square_pos M hM) n]
  change (Real.sqrt (normSq M hM (n+1)))⁻¹ *
      ((Real.sqrt (normSq M hM n))⁻¹ * normSq M hM (n+1)) = _
  calc
    _ = (Real.sqrt (normSq M hM (n+1)))⁻¹ *
        ((Real.sqrt (normSq M hM n))⁻¹ * (Real.sqrt (normSq M hM (n+1)))^2) := by
      rw [hs1]
    _ = _ := by
      field_simp [hp0.ne',hp1.ne'] <;> ring

end UniformLanczos.ActualOrthogonalJacobi20261130
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.monomial_orthogonal
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.lower_degree_orthogonal
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.multiplication_offband
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.multiplication_adjacent
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.actual_moment_scale
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.normSq_pos
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.actual_beta_ratio
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.normalized_norm
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.normalized_offband
#print axioms UniformLanczos.ActualOrthogonalJacobi20261130.normalized_adjacent
