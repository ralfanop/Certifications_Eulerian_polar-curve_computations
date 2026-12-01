import Mathlib
import SpecialImaginaryPoint.EulerianPascalClausenConvolution

open scoped BigOperators
noncomputable section
namespace Manuscript14PascalClausenIdentity
open PowerSeries
set_option maxHeartbeats 4000000

abbrev PS := PowerSeries ℂ

@[local simp] theorem derivative_ofNat (n : ℕ) [n.AtLeastTwo] :
    derivative (ofNat(n) : PS) = 0 := by
  change derivative (n : PS) = 0
  exact Derivation.map_natCast _ _

@[local simp] theorem derivative_neg32 : derivative (-32 : PS) = 0 := by
  rw [map_neg, derivative_ofNat, neg_zero]

def latticeCoeff (n : ℕ) : ℂ := (Nat.centralBinom n:ℂ)^2
def cubeCoeff (n : ℕ) : ℂ := (Nat.centralBinom n:ℂ)^3
def F : PS := PowerSeries.mk latticeCoeff
def H : PS := PowerSeries.mk cubeCoeff

theorem central_succ (n : ℕ) :
    ((n:ℂ)+1)*(Nat.centralBinom (n+1):ℂ)=
      2*(2*(n:ℂ)+1)*(Nat.centralBinom n:ℂ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem latticeCoeff_rec (n : ℕ) :
    ((n:ℂ)+1)^2*latticeCoeff (n+1)=4*(2*(n:ℂ)+1)^2*latticeCoeff n := by
  have h := congrArg (fun x : ℂ => x^2) (central_succ n)
  unfold latticeCoeff
  linear_combination h

theorem cubeCoeff_rec (n : ℕ) :
    ((n:ℂ)+1)^3*cubeCoeff (n+1)=8*(2*(n:ℂ)+1)^3*cubeCoeff n := by
  have h := congrArg (fun x : ℂ => x^3) (central_succ n)
  unfold cubeCoeff
  linear_combination h

def Eul (f : PS) : PS := X*derivative f
def D0 : PS := X*(1-16*X)
def D1 : PS := 1-32*X

def legOp (f : PS) : PS :=
  D0*derivative (derivative f)+D1*derivative f-4*f

def cubeOp (f : PS) : PS :=
  X^2*(1-64*X)*derivative (derivative (derivative f))+
    (3*X-288*X^2)*derivative (derivative f)+(1-208*X)*derivative f-8*f

def symOp (f : PS) : PS :=
  D0^2*derivative (derivative (derivative f))+
    3*D0*D1*derivative (derivative f)+(D1^2-48*D0)*derivative f-8*D1*f

def legTheta (f : PS) : PS :=
  Eul (Eul f)-X*(4*(4*Eul (Eul f)+4*Eul f+f))

def cubeTheta (f : PS) : PS :=
  Eul (Eul (Eul f))-X*(8*(8*Eul (Eul (Eul f))+12*Eul (Eul f)+6*Eul f+f))

def symTheta (f : PS) : PS :=
  Eul (Eul (Eul f))-X*(8*(4*Eul (Eul (Eul f))+6*Eul (Eul f)+4*Eul f+f))+
    X^2*(256*(Eul (Eul (Eul f))+3*Eul (Eul f)+3*Eul f+f))

theorem coeff_X_times (f : PS) (n : ℕ) :
    coeff n (X*f)=if 1≤n then coeff (n-1) f else 0 := by
  simpa only [pow_one] using (coeff_X_pow_mul' f 1 n)

theorem coeff_Eul (f : PS) (n : ℕ) :
    coeff n (Eul f)=(n:ℂ)*coeff n f := by
  unfold Eul
  rw [coeff_X_times]
  cases n with
  | zero => simp
  | succ n => simp [coeff_derivative,Nat.cast_succ,mul_comm]

@[local simp] theorem constantCoeff_Eul (f : PS) : constantCoeff (Eul f) = 0 := by
  unfold Eul
  simp

theorem legTheta_eq (f : PS) : legTheta f=X*legOp f := by
  unfold legTheta legOp Eul D0 D1
  simp only [Derivation.leibniz,derivative_X,smul_eq_mul]
  ring

theorem cubeTheta_eq (f : PS) : cubeTheta f=X*cubeOp f := by
  unfold cubeTheta cubeOp Eul
  simp only [Derivation.leibniz,Derivation.map_add,derivative_X,Derivation.map_one_eq_zero,smul_eq_mul,zero_mul,mul_zero,add_zero,zero_add]
  ring

theorem symTheta_eq (f : PS) : symTheta f=X*symOp f := by
  unfold symTheta symOp Eul D0 D1
  simp only [Derivation.leibniz,Derivation.map_add,derivative_X,Derivation.map_one_eq_zero,smul_eq_mul,zero_mul,mul_zero,add_zero,zero_add]
  ring

theorem lattice_legTheta : legTheta F=0 := by
  ext n
  cases n with
  | zero => simp [legTheta,coeff_Eul,coeff_X_times]
  | succ n =>
    simp [legTheta,coeff_Eul,coeff_X_times,F,Nat.cast_succ]
    linear_combination latticeCoeff_rec n

theorem cube_cubeTheta : cubeTheta H=0 := by
  ext n
  cases n with
  | zero => simp [cubeTheta,coeff_Eul,coeff_X_times]
  | succ n =>
    simp [cubeTheta,coeff_Eul,coeff_X_times,H,Nat.cast_succ]
    linear_combination cubeCoeff_rec n

theorem lattice_legOp : legOp F=0 := by
  have h := lattice_legTheta
  rw [legTheta_eq] at h
  exact (mul_eq_zero.mp h).resolve_left X_ne_zero

theorem cube_cubeOp : cubeOp H=0 := by
  have h := cube_cubeTheta
  rw [cubeTheta_eq] at h
  exact (mul_eq_zero.mp h).resolve_left X_ne_zero

theorem derivative_D0 : derivative D0=D1 := by
  unfold D0 D1
  simp [Derivation.leibniz,smul_eq_mul]
  ring

theorem derivative_D1 : derivative D1=(-32:PS) := by
  unfold D1
  simp [Derivation.leibniz,smul_eq_mul]

/-- Symmetric-square equation derived from the literal Legendre operator. -/
theorem symmetric_square (f : PS) (hf : legOp f=0) : symOp (f^2)=0 := by
  have h := hf
  unfold legOp at h
  have hd := congrArg (fun a : PS => derivative a) h
  have hd' : D0*derivative (derivative (derivative f))+
      2*D1*derivative (derivative f)-36*derivative f=0 := by
    simp [Derivation.leibniz,smul_eq_mul,derivative_D0,derivative_D1] at hd
    linear_combination hd
  unfold symOp
  simp [derivative_pow,Derivation.leibniz,smul_eq_mul]
  linear_combination 2*D0*f*hd'+6*D0*derivative f*h+2*D1*f*h

theorem D0_constant : constantCoeff D0=0 := by
  simp [D0]

def subD : PS →ₐ[ℂ] PS := PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' D0_constant)

theorem subD_X : subD X=D0 := by
  exact PowerSeries.substAlgHom_X _

theorem subD_derivative (f : PS) :
    derivative (subD f)=subD (derivative f)*D1 := by
  unfold subD
  rw [PowerSeries.coe_substAlgHom,PowerSeries.derivative_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero' D0_constant),derivative_D0]

/-- Exact quadratic substitution of the third-order equation.
The chain rule is the formal power-series chain rule, not an assumed
hypergeometric transformation. -/
theorem quadratic_pullback (f : PS) :
    symOp (subD f)=D1*subD (cubeOp f) := by
  unfold symOp cubeOp
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,subD_X,
    subD_derivative,Derivation.leibniz,smul_eq_mul,derivative_D1,derivative_neg32,mul_zero,zero_mul,add_zero,zero_add]
  unfold D0 D1
  ring

theorem transformed_cube_symOp : symOp (subD H)=0 := by
  rw [quadratic_pullback,cube_cubeOp,map_zero,mul_zero]

theorem lattice_square_symOp : symOp (F^2)=0 :=
  symmetric_square F lattice_legOp

/-- The coefficient recurrence is triangular and has a nonzero leading
coefficient at every positive degree. -/
theorem symTheta_coeff (f : PS) (n : ℕ) :
    coeff (n+1) (symTheta f)=
      ((n:ℂ)+1)^3*coeff (n+1) f-
      8*(4*(n:ℂ)^3+6*(n:ℂ)^2+4*(n:ℂ)+1)*coeff n f+
      256*(n:ℂ)^3*coeff (n-1) f := by
  cases n with
  | zero =>
    simp [symTheta,coeff_Eul,coeff_X_times,coeff_X_pow_mul']
  | succ n =>
    simp [symTheta,coeff_Eul,coeff_X_times,coeff_X_pow_mul',Nat.cast_succ]
    ring

theorem symTheta_unique (f g : PS) (hf : symTheta f=0) (hg : symTheta g=0)
    (h0 : coeff 0 f=coeff 0 g) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have hF := congrArg (fun a : PS => coeff (n+1) a) hf
      have hG := congrArg (fun a : PS => coeff (n+1) a) hg
      rw [symTheta_coeff,map_zero] at hF hG
      rw [ih n (by omega),ih (n-1) (by omega)] at hF
      have he : ((n:ℂ)+1)^3*(coeff (n+1) f-coeff (n+1) g)=0 := by
        linear_combination hF-hG
      have hn : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn))

theorem lattice_square_constant : coeff 0 (F^2)=1 := by
  rw [coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply]
  simp [F,latticeCoeff]

theorem transformed_cube_constant : coeff 0 (subD H)=1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  unfold subD
  rw [PowerSeries.coe_substAlgHom]
  change MvPowerSeries.constantCoeff (PowerSeries.subst D0 H) = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero D0_constant]
  change algebraMap ℂ ℂ (constantCoeff H) = 1
  simp [← coeff_zero_eq_constantCoeff_apply,H,cubeCoeff]

/-- The all-degree Clausen identity in the ring of formal complex power
series, with the exact lattice coefficients and the printed quadratic
substitution x(1-16x). -/
theorem clausen_formal_identity : F^2=subD H := by
  apply symTheta_unique
  · rw [symTheta_eq,lattice_square_symOp,mul_zero]
  · rw [symTheta_eq,transformed_cube_symOp,mul_zero]
  · rw [lattice_square_constant,transformed_cube_constant]

/-- Exact coefficient of the transformed factor, for all k and j. -/
theorem D0_power_coeff (k j : ℕ) :
    coeff j (D0^k)=if k≤j then (-16:ℂ)^(j-k)*(k.choose (j-k):ℂ) else 0 := by
  have he : D0=((Polynomial.X*(1-Polynomial.C (16:ℂ)*Polynomial.X):Polynomial ℂ):PS) := by
    simp [D0]
  rw [he,← Polynomial.coe_pow,coeff_coe]
  rw [mul_pow,Polynomial.coeff_X_pow_mul']
  split
  next h =>
    have hl : (1-Polynomial.C (16:ℂ)*Polynomial.X:Polynomial ℂ)^k =
        ∑ i ∈ Finset.range (k+1), Polynomial.C ((-16:ℂ)^i*(k.choose i:ℂ))*Polynomial.X^i := by
      rw [show (1-Polynomial.C (16:ℂ)*Polynomial.X:Polynomial ℂ)=
        Polynomial.C (-16)*Polynomial.X+1 by simp [sub_eq_add_neg,neg_mul,add_comm]]
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_pow,one_pow,mul_one]
      simp only [← Polynomial.C_pow,← Polynomial.C_eq_natCast,Polynomial.C_mul]
      ring
    rw [hl]
    simp only [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j-k≤k
    · rw [Finset.sum_eq_single_of_mem (j-k) (Finset.mem_range.mpr (by omega))]
      · simp
      · intro i hi hne; simp [Ne.symm hne]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k<j-k)]
      simp only [Nat.cast_zero,mul_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hh := Finset.mem_range.mp hi
      simp [show j-k≠i by omega]
  next _ => rfl

theorem transformed_cube_coeff (j : ℕ) :
    coeff j (subD H)=∑ k ∈ Finset.range (j+1),
      (-16:ℂ)^(j-k)*(k.choose (j-k):ℂ)*cubeCoeff k := by
  unfold subD
  rw [PowerSeries.coe_substAlgHom,PowerSeries.coeff_subst'
    (PowerSeries.HasSubst.of_constantCoeff_zero' D0_constant)]
  rw [finsum_eq_sum_of_support_subset _ (s:=Finset.range (j+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have h : k≤j := by have := Finset.mem_range.mp hk; omega
    rw [D0_power_coeff,if_pos h]
    simp [H,smul_eq_mul]
    ring
  · intro k hk
    apply Finset.mem_range.mpr
    by_contra! h
    have hk' : ¬ k≤j := by omega
    have hz : coeff k H • coeff j (D0^k)=0 := by rw [D0_power_coeff,if_neg hk',smul_zero]
    exact hk hz

/-- All-degree coefficient identity, not merely extraction from two
unidentified truncations. The lower summation terms vanish automatically. -/
theorem clausen_convolution (j : ℕ) :
    (∑ k ∈ Finset.range (j+1), latticeCoeff k*latticeCoeff (j-k))=
      ∑ k ∈ Finset.range (j+1), (-16:ℂ)^(j-k)*(k.choose (j-k):ℂ)*cubeCoeff k := by
  have h := congrArg (fun a : PS => coeff j a) clausen_formal_identity
  rw [transformed_cube_coeff,pow_two,coeff_mul] at h
  simpa [F,Finset.Nat.sum_antidiagonal_eq_sum_range_succ] using h


def latticeValue (z : ℂ) : ℂ := ∑' n, latticeCoeff n*z^n
def cubeValue (z : ℂ) : ℂ := ∑' n, cubeCoeff n*z^n

theorem lattice_norm_bound (n : ℕ) : ‖latticeCoeff n‖ ≤ (16:ℝ)^n := by
  have h : (Nat.centralBinom n:ℝ) ≤ (4:ℝ)^n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  unfold latticeCoeff
  rw [norm_pow, Complex.norm_natCast]
  calc
    (Nat.centralBinom n:ℝ)^2 ≤ ((4:ℝ)^n)^2 :=
      pow_le_pow_left₀ (by positivity) h _
    _ = 16^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

theorem cube_norm_bound (n : ℕ) : ‖cubeCoeff n‖ ≤ (64:ℝ)^n := by
  have h : (Nat.centralBinom n:ℝ) ≤ (4:ℝ)^n := by
    exact_mod_cast Nat.centralBinom_le_four_pow n
  unfold cubeCoeff
  rw [norm_pow, Complex.norm_natCast]
  calc
    (Nat.centralBinom n:ℝ)^3 ≤ ((4:ℝ)^n)^3 :=
      pow_le_pow_left₀ (by positivity) h _
    _ = 64^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

theorem lattice_absolute (z : ℂ) (hz : 16*‖z‖ < 1) :
    Summable (fun n => ‖latticeCoeff n*z^n‖) := by
  apply (summable_geometric_of_lt_one (by positivity : 0 ≤ 16*‖z‖) hz).of_nonneg_of_le
  · intro n; positivity
  · intro n
    rw [norm_mul,norm_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (lattice_norm_bound n) (by positivity)

theorem cube_absolute (z : ℂ) (hz : 64*‖z‖ < 1) :
    Summable (fun n => ‖cubeCoeff n*z^n‖) := by
  apply (summable_geometric_of_lt_one (by positivity : 0 ≤ 64*‖z‖) hz).of_nonneg_of_le
  · intro n; positivity
  · intro n
    rw [norm_mul,norm_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (cube_norm_bound n) (by positivity)

theorem lattice_square_value (z : ℂ) (hz : 16*‖z‖ < 1) :
    latticeValue z ^ 2 =
      ∑' j, (∑ k ∈ Finset.range (j+1),
        (-16:ℂ)^(j-k)*(k.choose (j-k):ℂ)*cubeCoeff k)*z^j := by
  unfold latticeValue
  rw [pow_two,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (lattice_absolute z hz) (lattice_absolute z hz)]
  apply tsum_congr
  intro j
  rw [← clausen_convolution,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have h : k+(j-k)=j := by have := Finset.mem_range.mp hk; omega
  have hp : z^j=z^k*z^(j-k) := by rw [← pow_add,h]
  rw [hp]
  ring

end Manuscript14PascalClausenIdentity
#print axioms Manuscript14PascalClausenIdentity.central_succ
#print axioms Manuscript14PascalClausenIdentity.latticeCoeff_rec
#print axioms Manuscript14PascalClausenIdentity.cubeCoeff_rec
#print axioms Manuscript14PascalClausenIdentity.coeff_X_times
#print axioms Manuscript14PascalClausenIdentity.coeff_Eul
#print axioms Manuscript14PascalClausenIdentity.legTheta_eq
#print axioms Manuscript14PascalClausenIdentity.cubeTheta_eq
#print axioms Manuscript14PascalClausenIdentity.symTheta_eq
#print axioms Manuscript14PascalClausenIdentity.lattice_legTheta
#print axioms Manuscript14PascalClausenIdentity.cube_cubeTheta
#print axioms Manuscript14PascalClausenIdentity.lattice_legOp
#print axioms Manuscript14PascalClausenIdentity.cube_cubeOp
#print axioms Manuscript14PascalClausenIdentity.derivative_D0
#print axioms Manuscript14PascalClausenIdentity.derivative_D1
#print axioms Manuscript14PascalClausenIdentity.symmetric_square
#print axioms Manuscript14PascalClausenIdentity.D0_constant
#print axioms Manuscript14PascalClausenIdentity.subD_X
#print axioms Manuscript14PascalClausenIdentity.subD_derivative
#print axioms Manuscript14PascalClausenIdentity.quadratic_pullback
#print axioms Manuscript14PascalClausenIdentity.transformed_cube_symOp
#print axioms Manuscript14PascalClausenIdentity.lattice_square_symOp
#print axioms Manuscript14PascalClausenIdentity.symTheta_coeff
#print axioms Manuscript14PascalClausenIdentity.symTheta_unique
#print axioms Manuscript14PascalClausenIdentity.lattice_square_constant
#print axioms Manuscript14PascalClausenIdentity.transformed_cube_constant
#print axioms Manuscript14PascalClausenIdentity.clausen_formal_identity
#print axioms Manuscript14PascalClausenIdentity.D0_power_coeff
#print axioms Manuscript14PascalClausenIdentity.transformed_cube_coeff
#print axioms Manuscript14PascalClausenIdentity.clausen_convolution

#print axioms Manuscript14PascalClausenIdentity.lattice_norm_bound
#print axioms Manuscript14PascalClausenIdentity.cube_norm_bound
#print axioms Manuscript14PascalClausenIdentity.lattice_absolute
#print axioms Manuscript14PascalClausenIdentity.cube_absolute
#print axioms Manuscript14PascalClausenIdentity.lattice_square_value
