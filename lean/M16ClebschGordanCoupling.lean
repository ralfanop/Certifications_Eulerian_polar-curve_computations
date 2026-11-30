import Mathlib

/-! SU(2) orbital/spin coupling algebra for M16.
The angular generators have normalization [J_i,J_j]=2J_k. The
Clifford generators have c_i²=-1, c_i c_j=c_k in cyclic order.
The tensor factor commutations are explicit hypotheses, to be
instantiated by the symmetric-power representations. This derives
the spin-half splitting and spin-one total Casimir relation rather
than asserting the geometric Peter–Weyl decomposition. -/

noncomputable section

namespace M16ClebschGordanCoupling

section Ring

variable {R : Type*} [Ring R]

theorem reorder_pair (a b j k : R) (h : j*b=b*j) :
    (a*j)*(b*k) = (a*b)*(j*k) := by
  calc
    _ = a*(j*b)*k := by noncomm_ring
    _ = a*(b*j)*k := by rw [h]
    _ = _ := by noncomm_ring

theorem diagonal_square (a j : R) (hc : j*a=a*j) (ha : a*a = -1) :
    (a*j)*(a*j) = -(j*j) := by
  rw [reorder_pair a a j j hc,ha]
  noncomm_ring

theorem cyclic_cross (a b c j k l : R)
    (hjb : j*b=b*j) (hka : k*a=a*k)
    (hab : a*b=c) (hba : b*a= -c) (hjk : j*k-k*j=2*l) :
    (a*j)*(b*k)+(b*k)*(a*j)=2*(c*l) := by
  rw [reorder_pair a b j k hjb,reorder_pair b a k j hka,hab,hba]
  calc
    c*(j*k)+(-c)*(k*j) = c*(j*k-k*j) := by noncomm_ring
    _ = _ := by rw [hjk]; noncomm_ring

def coupling (a b c j k l : R) : R := a*j+b*k+c*l

theorem spin_half_square (a b c j k l : R)
    (haa : a*a= -1) (hbb : b*b= -1) (hcc : c*c= -1)
    (hab : a*b=c) (hba : b*a= -c)
    (hbc : b*c=a) (hcb : c*b= -a)
    (hca : c*a=b) (hac : a*c= -b)
    (hjk : j*k-k*j=2*l) (hkl : k*l-l*k=2*j)
    (hlj : l*j-j*l=2*k)
    (hja : j*a=a*j) (hjb : j*b=b*j) (hjc : j*c=c*j)
    (hka : k*a=a*k) (hkb : k*b=b*k) (hkc : k*c=c*k)
    (hla : l*a=a*l) (hlb : l*b=b*l) (hlc : l*c=c*l) :
    coupling a b c j k l * coupling a b c j k l =
      -(j*j+k*k+l*l)+2*coupling a b c j k l := by
  unfold coupling
  calc
    _ = (a*j)*(a*j)+(b*k)*(b*k)+(c*l)*(c*l)+
        ((a*j)*(b*k)+(b*k)*(a*j))+
        ((b*k)*(c*l)+(c*l)*(b*k))+
        ((c*l)*(a*j)+(a*j)*(c*l)) := by noncomm_ring
    _ = _ := by
      rw [diagonal_square a j hja haa,diagonal_square b k hkb hbb,
        diagonal_square c l hlc hcc,
        cyclic_cross a b c j k l hjb hka hab hba hjk,
        cyclic_cross b c a k l j hkc hlb hbc hcb hkl,
        cyclic_cross c a b l j k hla hjc hca hac hlj]
      noncomm_ring

theorem total_casimir_one (a j : R) (h : j*a=a*j) :
    -( (j+2*a)*(j+2*a) ) = -(j*j)-4*(a*a)-4*(a*j) := by
  calc
    _ = -(j*j)-4*(a*a)-2*(j*a)-2*(a*j) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Spin one acts through twice the cross-product representation. Its
Casimir is minus eight, hence the total Casimir differs by the
orbital Casimir plus eight minus four times the curl coupling. -/
theorem spin_one_total_casimir (a b c j k l : R)
    (hja : j*a=a*j) (hkb : k*b=b*k) (hlc : l*c=c*l)
    (hspin : a*a+b*b+c*c= -2) :
    -((j+2*a)*(j+2*a)+(k+2*b)*(k+2*b)+(l+2*c)*(l+2*c)) =
      -(j*j+k*k+l*l)+8-4*coupling a b c j k l := by
  unfold coupling
  calc
    _ = -((j+2*a)*(j+2*a)) - ((k+2*b)*(k+2*b)) -
      ((l+2*c)*(l+2*c)) := by noncomm_ring
    _ = -(j*j+k*k+l*l)-4*(a*a+b*b+c*c)-4*(a*j+b*k+c*l) := by
      rw [total_casimir_one a j hja]
      have hk := total_casimir_one b k hkb
      have hl := total_casimir_one c l hlc
      calc
        _ = (-(j*j)-4*(a*a)-4*(a*j)) +
            (-((k+2*b)*(k+2*b))) + (-((l+2*c)*(l+2*c))) := by noncomm_ring
        _ = _ := by rw [hk,hl]; noncomm_ring
    _ = _ := by
      rw [hspin, show (4:R) * (-2) = -8 by norm_num, sub_neg_eq_add]

end Ring

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The spin-half coupling has spectral roots n+2 and -n if the
orbital Casimir is n(n+2). These explicit complementary projections
construct the two eigenspaces from the quadratic identity. -/
def plusProjection (S : E →ₗ[ℂ] E) (n : ℕ) (x : E) : E :=
  (2*((n:ℂ)+1))⁻¹ • (S x + (n:ℂ) • x)

def minusProjection (S : E →ₗ[ℂ] E) (n : ℕ) (x : E) : E :=
  (2*((n:ℂ)+1))⁻¹ • (((n:ℂ)+2) • x - S x)

theorem split_denominator_ne (n : ℕ) : (2*((n:ℂ)+1)) ≠ 0 := by
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  have hc : (n:ℂ)+1 ≠ 0 := by exact_mod_cast h
  exact mul_ne_zero (by norm_num) hc

theorem projections_sum (S : E →ₗ[ℂ] E) (n : ℕ) (x : E) :
    plusProjection S n x + minusProjection S n x = x := by
  calc
    _ = ((2*((n:ℂ)+1))⁻¹ * (2*((n:ℂ)+1))) • x := by
      unfold plusProjection minusProjection
      module
    _ = x := by rw [inv_mul_cancel₀ (split_denominator_ne n),one_smul]

theorem plus_eigen (S : E →ₗ[ℂ] E) (n : ℕ)
    (h : ∀ x, S (S x) = (2:ℂ) • S x + ((n:ℂ)*((n:ℂ)+2)) • x)
    (x : E) : S (plusProjection S n x) = ((n:ℂ)+2) • plusProjection S n x := by
  unfold plusProjection
  rw [map_smul,map_add,map_smul,h]
  module

theorem minus_eigen (S : E →ₗ[ℂ] E) (n : ℕ)
    (h : ∀ x, S (S x) = (2:ℂ) • S x + ((n:ℂ)*((n:ℂ)+2)) • x)
    (x : E) : S (minusProjection S n x) = -(n:ℂ) • minusProjection S n x := by
  unfold minusProjection
  rw [map_smul,map_sub,map_smul,h]
  module

theorem eigenspaces_disjoint (S : E →ₗ[ℂ] E) (n : ℕ) (x : E)
    (hp : S x = ((n:ℂ)+2) • x) (hm : S x = -(n:ℂ) • x) : x = 0 := by
  have he : ((n:ℂ)+2) • x = -(n:ℂ) • x := hp.symm.trans hm
  have hz : (2*((n:ℂ)+1)) • x = 0 := by
    calc
      _ = ((n:ℂ)+2) • x - (-(n:ℂ)) • x := by module
      _ = 0 := by rw [he,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (split_denominator_ne n)

def shiftedDirac (S : E →ₗ[ℂ] E) (x : E) : E :=
  S x - (3/2:ℂ) • x

theorem dirac_split (S : E →ₗ[ℂ] E) (n : ℕ)
    (h : ∀ x, S (S x) = (2:ℂ) • S x + ((n:ℂ)*((n:ℂ)+2)) • x)
    (x : E) :
    plusProjection S n x + minusProjection S n x = x ∧
    shiftedDirac S (plusProjection S n x) = ((n:ℂ)+1/2) • plusProjection S n x ∧
    shiftedDirac S (minusProjection S n x) = (-((n:ℂ)+3/2)) • minusProjection S n x := by
  refine ⟨projections_sum S n x,?_,?_⟩
  · rw [shiftedDirac,plus_eigen S n h]
    module
  · rw [shiftedDirac,minus_eigen S n h]
    module

end Linear

-- Dimensions of the spin-one and spin-half Clebsch–Gordan lists,
-- with the exceptional small orbital levels explicitly accounted for.
theorem spin_half_dimension (n : ℕ) : (n+2)+n = 2*(n+1) := by omega

theorem spin_one_dimension (n : ℕ) :
    (n+3)+(n+1)+(n-1) = 3*(n+1) ↔ 1 ≤ n := by omega

theorem dirac_multiplicity_reindex (n : ℕ) :
    (n+1)*(n+2) = (n+2)*(n+1) := by ring

theorem hodge_multiplicity_reindex (n : ℕ) :
    (n+1)*(n+3)+(n+3)*(n+1) = 2*((n+2)^2-1) := by
  have h : (n+2)^2 = (n+1)*(n+3)+1 := by ring
  rw [h,Nat.add_sub_cancel]
  ring

#print axioms reorder_pair
#print axioms diagonal_square
#print axioms cyclic_cross
#print axioms spin_half_square
#print axioms total_casimir_one
#print axioms spin_one_total_casimir
#print axioms split_denominator_ne
#print axioms projections_sum
#print axioms plus_eigen
#print axioms minus_eigen
#print axioms eigenspaces_disjoint
#print axioms dirac_split
#print axioms spin_half_dimension
#print axioms spin_one_dimension
#print axioms dirac_multiplicity_reindex
#print axioms hodge_multiplicity_reindex
end M16ClebschGordanCoupling
