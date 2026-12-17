import Mathlib
noncomputable section
namespace Manuscript17.Dec16FiniteTransport
open Set Matrix
/-! Proposition prop:m17-res-cycles. The holomorphic functional calculus,
Jordan classification and Floquet diagonalisation are classical inputs.
This file verifies residual spectral fibre transport, the actual
length-two transported block and the endpoint criterion on Floquet
angles in the notation of the manuscript. -/
def fiber (T : ℝ → ℝ) (w : ℝ) : Set ℝ := {x | x ∈ Icc (-1) 1 ∧ T x=w}
def transported (T G : ℝ → ℝ) (w : ℝ) := G '' fiber T w

theorem transported_member (T G : ℝ → ℝ) (w y : ℝ) :
    y ∈ transported T G w ↔ ∃ x ∈ Icc (-1:ℝ) 1, T x=w ∧ G x=y := by
  simp [transported,fiber,and_assoc]
theorem transported_inverse (T G H : ℝ → ℝ) (w y : ℝ)
    (hHG : ∀ x ∈ Icc (-1:ℝ) 1, H (G x)=x)
    (hy : H y ∈ Icc (-1:ℝ) 1) (hGH : G (H y)=y) :
    y ∈ transported T G w ↔ T (H y)=w := by
  rw [transported_member]
  constructor
  · rintro ⟨x,hx,hTx,rfl⟩
    rw [hHG x hx,hTx]
  · intro h; exact ⟨H y,hy,h,hGH⟩
theorem transported_injective (G : ℝ → ℝ) (hG : StrictMonoOn G (Icc (-1:ℝ) 1))
    (x y : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    G x=G y ↔ x=y := by
  constructor
  · exact hG.injOn hx hy
  · rintro rfl; rfl
theorem transported_lower (G : ℝ → ℝ) (hG : MonotoneOn G (Icc (-1:ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : G (-1)≤G x :=
  hG (by constructor <;> norm_num) hx hx.1
theorem transported_upper (G : ℝ → ℝ) (hG : MonotoneOn G (Icc (-1:ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : G x≤G 1 :=
  hG hx (by constructor <;> norm_num) hx.2
theorem transported_lower_exact (G : ℝ → ℝ) (hG : StrictMonoOn G (Icc (-1:ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : G x=G (-1) ↔ x= -1 :=
  transported_injective G hG x (-1) hx (by constructor <;> norm_num)
theorem transported_upper_exact (G : ℝ → ℝ) (hG : StrictMonoOn G (Icc (-1:ℝ) 1))
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : G x=G 1 ↔ x=1 :=
  transported_injective G hG x 1 hx (by constructor <;> norm_num)

def Jordan (x d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x,d;0,x]
def N : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
def D (d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![d,0;0,1]
def Dinv (d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![d⁻¹,0;0,1]

theorem nilpotent_square : N*N=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N,Matrix.mul_apply,Fin.sum_univ_two]
theorem nilpotent_nonzero : N≠0 := by
  intro h
  have hh := congrFun (congrFun h 0) 1
  norm_num [N] at hh
theorem jordan_scalar_nilpotent (x d : ℂ) : Jordan x d=x • (1:Matrix (Fin 2) (Fin 2) ℂ)+d • N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jordan,N,Matrix.one_apply]
theorem scaled_nilpotent_square (d : ℂ) : (d • N)*(d • N)=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N,Matrix.mul_apply,Fin.sum_univ_two]
theorem scaled_nilpotent_nonzero (d : ℂ) (hd : d≠0) : d • N≠0 := by
  intro h
  have hh := congrFun (congrFun h 0) 1
  apply hd
  simpa [N] using hh
theorem Jordan_transport_taylor (x g dg : ℂ) :
    Jordan g dg-g • (1:Matrix (Fin 2) (Fin 2) ℂ)=dg • N := by
  rw [jordan_scalar_nilpotent]
  abel
theorem diagonal_inverse_left (d : ℂ) (hd : d≠0) : Dinv d*D d=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,Dinv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,hd]
theorem diagonal_inverse_right (d : ℂ) (hd : d≠0) : D d*Dinv d=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,Dinv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,hd]
theorem actual_jordan_similarity (g dg : ℂ) (hd : dg≠0) :
    Dinv dg*Jordan g dg*D dg=Jordan g 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,Dinv,Jordan,Matrix.mul_apply,Fin.sum_univ_two,hd,mul_comm,mul_left_comm,mul_assoc]
theorem jordan_derivative_zero (g : ℂ) : Jordan g 0=g • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [jordan_scalar_nilpotent,zero_smul,add_zero]

def angle (n k : ℕ) (φ : ℝ) := (2*Real.pi*(k:ℝ)+φ)/(n:ℝ)
def phase (n k : ℕ) (φ : ℝ) := Real.cos (angle n k φ)

theorem phase_range (n k : ℕ) (φ : ℝ) : phase n k φ ∈ Icc (-1:ℝ) 1 :=
  ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
theorem angle_zero_phase (n : ℕ) : angle n 0 0=0 := by simp [angle]
theorem periodic_upper (n : ℕ) : phase n 0 0=1 := by simp [phase,angle]
theorem angle_antiperiodic_lower (n k : ℕ) (hn : 0<n) (hk : 2*k+1=n) :
    angle n k Real.pi=Real.pi := by
  have hnc : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hkc : 2*(k:ℝ)+1=(n:ℝ) := by exact_mod_cast hk
  unfold angle
  apply (div_eq_iff hnc).2
  linear_combination Real.pi*hkc
theorem even_periodic_lower (n k : ℕ) (hn : 0<n) (hk : 2*k=n) :
    phase n k 0= -1 := by
  have hnc : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hkc : 2*(k:ℝ)=(n:ℝ) := by exact_mod_cast hk
  have h : angle n k 0=Real.pi := by
    unfold angle
    apply (div_eq_iff hnc).2
    linear_combination Real.pi*hkc
  rw [phase,h,Real.cos_pi]
theorem odd_antiperiodic_lower (n k : ℕ) (hn : 0<n) (hk : 2*k+1=n) :
    phase n k Real.pi= -1 := by
  rw [phase,angle_antiperiodic_lower n k hn hk,Real.cos_pi]
theorem finite_even_endpoints (G : ℝ → ℝ) (n k : ℕ) (hn : 0<n) (hk : 2*k=n) :
    G (phase n k 0)=G (-1) ∧ G (phase n 0 0)=G 1 := by
  rw [even_periodic_lower n k hn hk,periodic_upper]
  exact ⟨rfl,rfl⟩
theorem finite_even_condition (G : ℝ → ℝ) (n k : ℕ) (hn : 0<n) (hk : 2*k=n) :
    G (phase n 0 0)/G (phase n k 0)=G 1/G (-1) := by
  rw [periodic_upper,even_periodic_lower n k hn hk]
#print axioms transported_member
#print axioms transported_inverse
#print axioms transported_injective
#print axioms transported_lower
#print axioms transported_upper
#print axioms transported_lower_exact
#print axioms transported_upper_exact
#print axioms nilpotent_square
#print axioms nilpotent_nonzero
#print axioms jordan_scalar_nilpotent
#print axioms scaled_nilpotent_square
#print axioms scaled_nilpotent_nonzero
#print axioms Jordan_transport_taylor
#print axioms diagonal_inverse_left
#print axioms diagonal_inverse_right
#print axioms actual_jordan_similarity
#print axioms jordan_derivative_zero
#print axioms phase_range
#print axioms angle_zero_phase
#print axioms periodic_upper
#print axioms angle_antiperiodic_lower
#print axioms even_periodic_lower
#print axioms odd_antiperiodic_lower
#print axioms finite_even_endpoints
#print axioms finite_even_condition
end Manuscript17.Dec16FiniteTransport
