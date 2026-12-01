import SpecialImaginaryPoint.EulerianPascalComplexPeriod
import Mathlib.RingTheory.PowerSeries.Derivative

/-! M14.130 (258–259): exact all-degree formal Clausen identity by
symmetric-square differential equation and recurrence uniqueness.
This is a formal power series identity; convergence and evaluation of
the substituted formal series as analytic functions are a separate bridge. -/
open scoped BigOperators PowerSeries
noncomputable section
namespace Manuscript14PascalClausenFormal
open PowerSeries
abbrev PS := PowerSeries ℂ
local notation "x" => (PowerSeries.X : PS)
local notation "D" => (PowerSeries.derivative (R:=ℂ))
local notation "cf" => (PowerSeries.coeff (R:=ℂ))
set_option maxHeartbeats 4000000

def fSeries : PS := PowerSeries.mk Manuscript14PascalComplexPeriod.coeff

def cubeCoeff (n : ℕ) : ℂ := (Nat.centralBinom n:ℂ)^3/64^n
def hSeries : PS := PowerSeries.mk cubeCoeff

def A : PS := x*(1-x)
def B : PS := 1-2*x
def substArg : PS := 4*A

def E (f : PS) : PS := x*D f

theorem cf_x_zero (f : PS) : cf 0 (x*f)=0 := by
  rw [← pow_one x,PowerSeries.coeff_X_pow_mul']
  simp

theorem cf_x_succ (f : PS) (n : ℕ) : cf (n+1) (x*f)=cf n f := by
  rw [← pow_one x,PowerSeries.coeff_X_pow_mul]
  
theorem cf_E (f : PS) (n : ℕ) : cf n (E f) = (n:ℂ)*cf n f := by
  cases n with
  | zero => simp [E,cf_x_zero]
  | succ n =>
    rw [E,cf_x_succ,PowerSeries.coeff_derivative]
    push_cast
    ring

theorem D_mul (f g : PS) : D (f*g)=f*D g+g*D f := by
  simpa [smul_eq_mul] using D.leibniz f g

private theorem D_nat (k : ℕ) : D (k:PS)=0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,map_add,ih,PowerSeries.derivative_one,add_zero]

theorem D_A : D A=B := by
  unfold A B
  simp [D_mul] <;> ring

theorem D_B : D B= -2 := by
  have h2 : D (2:PS)=0 := by
    exact D_nat 2
  unfold B
  simp [D_mul,PowerSeries.derivative_one,h2] <;> ring

theorem E2 (f : PS) : E (E f)=x^2*D (D f)+x*D f := by
  simp only [E,D_mul,PowerSeries.derivative_X]
  ring

theorem E3 (f : PS) :
    E (E (E f))=x^3*D (D (D f))+3*x^2*D (D f)+x*D f := by
  rw [E2]
  unfold E
  simp only [map_add,D_mul,PowerSeries.derivative_X,PowerSeries.derivative_pow,PowerSeries.derivative_one]
  ring

theorem cube_recurrence (n : ℕ) :
    ((n:ℂ)+1)^3*cubeCoeff (n+1)=((n:ℂ)+1/2)^3*cubeCoeff n := by
  have h : ((n:ℂ)+1)*(Nat.centralBinom (n+1):ℂ)=
    2*(2*(n:ℂ)+1)*(Nat.centralBinom n:ℂ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h3 := congrArg (fun z:ℂ=>z^3) h
  have he : ((n:ℂ)+1)^3*(Nat.centralBinom (n+1):ℂ)^3 =
      64*((n:ℂ)+1/2)^3*(Nat.centralBinom n:ℂ)^3 := by
    linear_combination h3
  unfold cubeCoeff
  rw [pow_succ]
  calc
    _ = (((n:ℂ)+1)^3*(Nat.centralBinom (n+1):ℂ)^3)/(64^n*64) := by ring
    _ = _ := by rw [he]; ring

theorem f_euler : 4*E (E fSeries)-x*(4*E (E fSeries)+4*E fSeries+fSeries)=0 := by
  ext n
  cases n with
  | zero => simp only [map_sub,map_add,map_zero,PowerSeries.coeff_ofNat_mul,cf_x_zero,cf_E,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  | succ n =>
    simp only [map_sub,map_add,map_zero,PowerSeries.coeff_ofNat_mul,cf_E,cf_x_succ,fSeries,PowerSeries.coeff_mk,Nat.cast_succ]
    have h := Manuscript14PascalComplexPeriod.picard_fuchs_coeff n
    linear_combination 4*h

theorem h_euler :
    8*E (E (E hSeries))-x*(8*E (E (E hSeries))+12*E (E hSeries)+6*E hSeries+hSeries)=0 := by
  ext n
  cases n with
  | zero => simp only [map_sub,map_add,map_zero,PowerSeries.coeff_ofNat_mul,cf_x_zero,cf_E,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
  | succ n =>
    simp only [map_sub,map_add,map_zero,PowerSeries.coeff_ofNat_mul,cf_E,cf_x_succ,hSeries,PowerSeries.coeff_mk,Nat.cast_succ]
    have h := cube_recurrence n
    linear_combination 8*h

def fOp (f : PS) : PS := 4*A*D (D f)+4*B*D f-f

def hOp (f : PS) : PS :=
  8*x^2*(1-x)*D (D (D f))+(24*x-36*x^2)*D (D f)+(8-26*x)*D f-f

theorem f_ode : fOp fSeries=0 := by
  apply mul_left_cancel₀ PowerSeries.X_ne_zero
  calc
    x*fOp fSeries = 4*E (E fSeries)-x*(4*E (E fSeries)+4*E fSeries+fSeries) := by
      rw [E2]
      unfold fOp A B E
      ring
    _ = x*0 := by rw [f_euler,mul_zero]

theorem h_ode : hOp hSeries=0 := by
  apply mul_left_cancel₀ PowerSeries.X_ne_zero
  calc
    x*hOp hSeries =
      8*E (E (E hSeries))-x*(8*E (E (E hSeries))+12*E (E hSeries)+6*E hSeries+hSeries) := by
      rw [E3,E2]
      unfold hOp E
      ring
    _ = x*0 := by rw [h_euler,mul_zero]

def squareOp (g : PS) : PS :=
  2*A^2*D (D (D g))+6*A*B*D (D g)+2*(B^2-3*A)*D g-B*g

theorem square_ode (f : PS) (hf : fOp f=0) : squareOp (f^2)=0 := by
  have hd := congrArg (fun v:PS=>D v) hf
  have h1 : 4*A*D (D (D f))+8*B*D (D f)-9*D f=0 := by
    simp only [fOp,map_sub,map_add,map_zero,D_mul,D_A,D_B] at hd
    have h4 : D (4:PS)=0 := D_nat 4
    rw [h4] at hd
    linear_combination hd
  unfold squareOp
  simp only [pow_two,D_mul,map_add]
  unfold fOp at hf
  linear_combination (A*f)*h1+(3*A*D f+B*f)*hf

theorem substArg_hasSubst : HasSubst substArg := by
  apply HasSubst.of_constantCoeff_zero'
  simp [substArg,A]

def T : PS →ₐ[ℂ] PS := substAlgHom substArg_hasSubst

theorem T_x : T x=substArg := substAlgHom_X substArg_hasSubst

theorem D_T (f : PS) : D (T f)=T (D f)*(4*B) := by
  change D ((substAlgHom substArg_hasSubst) f)=_
  rw [coe_substAlgHom,derivative_subst substArg_hasSubst]
  have he : D substArg=4*B := by
    unfold substArg
    simp [D_mul,D_A,show D (4:PS)=0 from D_nat 4] <;> ring
  rw [he]
  simp only [T,coe_substAlgHom]

theorem D_T2 (f : PS) : D (D (T f))=16*B^2*T (D (D f))-8*T (D f) := by
  rw [D_T,D_mul,D_T]
  simp [D_mul,D_B,show D (4:PS)=0 from D_nat 4] <;> ring

theorem D_T3 (f : PS) :
    D (D (D (T f)))=64*B^3*T (D (D (D f)))-96*B*T (D (D f)) := by
  rw [D_T2]
  simp only [map_sub,D_mul,D_T,PowerSeries.derivative_pow,D_B]
  have h16 : D (16:PS)=0 := D_nat 16
  have h8 : D (8:PS)=0 := D_nat 8
  rw [h16,h8]
  ring

theorem pulled_square_ode : squareOp (T hSeries)=0 := by
  have h := congrArg T h_ode
  simp only [hOp,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,map_zero,T_x,substArg] at h
  unfold squareOp
  rw [D_T3,D_T2,D_T]
  have hB : B^2=1-4*A := by unfold A B; ring
  calc
    _ = B*(8*(4*A)^2*(1-4*A)*T (D (D (D hSeries)))+
      (24*(4*A)-36*(4*A)^2)*T (D (D hSeries))+
      (8-26*(4*A))*T (D hSeries)-T hSeries) := by
        unfold A B
        ring
    _ = 0 := by rw [h,mul_zero]

def recOp (g : PS) : PS :=
  2*E (E (E g))-x*(4*E (E (E g))+6*E (E g)+4*E g+g)+
    2*(x*(x*(E (E (E g))+3*E (E g)+3*E g+g)))

theorem recOp_eq (g : PS) : recOp g=x*squareOp g := by
  unfold recOp squareOp
  rw [E3,E2]
  unfold E A B
  ring

theorem rec_coeff_zero (g : PS) : cf 1 (recOp g)=2*cf 1 g-cf 0 g := by
  simp only [recOp,map_add,map_sub,PowerSeries.coeff_ofNat_mul,cf_x_succ,cf_x_zero,cf_E,Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,one_mul,add_zero,sub_zero] <;> ring

theorem rec_coeff_succ (g : PS) (n : ℕ) :
    cf (n+2) (recOp g)=
      2*((n:ℂ)+2)^3*cf (n+2) g-
      (4*((n:ℂ)+1)^3+6*((n:ℂ)+1)^2+4*((n:ℂ)+1)+1)*cf (n+1) g+
      2*((n:ℂ)+1)^3*cf n g := by
  simp [recOp,cf_E,cf_x_zero,cf_x_succ,Nat.cast_add,Nat.cast_one] <;> ring

theorem square_ode_unique (f g : PS) (hf : squareOp f=0) (hg : squareOp g=0)
    (h0 : cf 0 f=cf 0 g) : f=g := by
  have hrf : recOp f=0 := by rw [recOp_eq,hf,mul_zero]
  have hrg : recOp g=0 := by rw [recOp_eq,hg,mul_zero]
  have h1 : cf 1 f=cf 1 g := by
    have hf1 := congrArg (cf 1) hrf
    have hg1 := congrArg (cf 1) hrg
    rw [rec_coeff_zero,map_zero] at hf1 hg1
    linear_combination (hf1-hg1+h0)/2
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact h0
    · exact h1
    · have hf2 := congrArg (cf (n+2)) hrf
      have hg2 := congrArg (cf (n+2)) hrg
      rw [rec_coeff_succ,map_zero] at hf2 hg2
      have ha := ih n (by omega)
      have hb := ih (n+1) (by omega)
      rw [ha,hb] at hf2
      have hc : (2*((n:ℂ)+2)^3)≠0 := by
        apply mul_ne_zero (by norm_num)
        apply pow_ne_zero
        exact_mod_cast (show n+2≠0 by omega)
      apply mul_left_cancel₀ hc
      linear_combination hf2-hg2

theorem formal_clausen : fSeries^2=T hSeries := by
  apply square_ode_unique _ _ (square_ode fSeries f_ode) pulled_square_ode
  simp only [pow_two,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,T,coe_substAlgHom]
  have hsub : PowerSeries.constantCoeff (hSeries.subst substArg) = PowerSeries.constantCoeff hSeries := by
    change MvPowerSeries.constantCoeff (hSeries.subst substArg) = PowerSeries.constantCoeff hSeries
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by
      change PowerSeries.constantCoeff substArg = 0
      simp [substArg,A])]
    simp
  rw [hsub]
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply,fSeries,hSeries,cubeCoeff,
    Manuscript14PascalComplexPeriod.coeff_complex_formula,Nat.centralBinom]

#print axioms Manuscript14PascalClausenFormal.cf_x_zero
#print axioms Manuscript14PascalClausenFormal.cf_x_succ
#print axioms Manuscript14PascalClausenFormal.cf_E
#print axioms Manuscript14PascalClausenFormal.D_mul
#print axioms Manuscript14PascalClausenFormal.D_A
#print axioms Manuscript14PascalClausenFormal.D_B
#print axioms Manuscript14PascalClausenFormal.E2
#print axioms Manuscript14PascalClausenFormal.E3
#print axioms Manuscript14PascalClausenFormal.cube_recurrence
#print axioms Manuscript14PascalClausenFormal.f_euler
#print axioms Manuscript14PascalClausenFormal.h_euler
#print axioms Manuscript14PascalClausenFormal.f_ode
#print axioms Manuscript14PascalClausenFormal.h_ode
#print axioms Manuscript14PascalClausenFormal.square_ode
#print axioms Manuscript14PascalClausenFormal.substArg_hasSubst
#print axioms Manuscript14PascalClausenFormal.T_x
#print axioms Manuscript14PascalClausenFormal.D_T
#print axioms Manuscript14PascalClausenFormal.D_T2
#print axioms Manuscript14PascalClausenFormal.D_T3
#print axioms Manuscript14PascalClausenFormal.pulled_square_ode
#print axioms Manuscript14PascalClausenFormal.recOp_eq
#print axioms Manuscript14PascalClausenFormal.rec_coeff_zero
#print axioms Manuscript14PascalClausenFormal.rec_coeff_succ
#print axioms Manuscript14PascalClausenFormal.square_ode_unique
#print axioms Manuscript14PascalClausenFormal.formal_clausen
end Manuscript14PascalClausenFormal
