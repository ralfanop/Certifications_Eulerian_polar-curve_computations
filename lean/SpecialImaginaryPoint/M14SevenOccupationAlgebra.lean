import Mathlib

/-! Example 8.7 (234)-(235), exact seven-mode occupation representation.
An algebraic finite-support domain for the actual occupation-number
operators and Hamiltonian. The Hilbert-space completion and unbounded
self-adjoint domain are separate; no classical Fock theorem is reproved. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.SevenOccupationAlgebra
open scoped BigOperators
abbrev Mode := Fin 7
abbrev Occupation := Mode → ℕ
abbrev Core := Occupation →₀ ℂ

def ket (n : Occupation) : Core := Finsupp.single n 1
def raise (k : Mode) (n : Occupation) : Occupation := Function.update n k (n k+1)
def lower (k : Mode) (n : Occupation) : Occupation := Function.update n k (n k-1)
def excitation (k : Mode) : Occupation := raise k 0

theorem raise_lower (k : Mode) (n : Occupation) (hn : 0 < n k) :
    raise k (lower k n)=n := by
  funext j
  by_cases hj : j=k
  · subst j
    simp [raise,lower]
    omega
  · simp [raise,lower,Function.update_of_ne hj]

theorem lower_raise (k : Mode) (n : Occupation) : lower k (raise k n)=n := by
  funext j
  by_cases hj : j=k
  · subst j
    simp [raise,lower]
  · simp [raise,lower,Function.update_of_ne hj]

theorem excitation_injective : Function.Injective excitation := by
  intro k l h
  by_contra hn
  have he := congrFun h k
  simp [excitation,raise,Function.update_of_ne hn] at he

def create (k : Mode) : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun n : Occupation =>
    (Real.sqrt (n k+1:ℝ):ℂ) • ket (raise k n))

def destroy (k : Mode) : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun n : Occupation =>
    (Real.sqrt (n k:ℝ):ℂ) • ket (lower k n))

def number (k : Mode) : Core →ₗ[ℂ] Core :=
  Finsupp.linearCombination ℂ (fun n : Occupation => (n k:ℂ) • ket n)

theorem create_ket (k : Mode) (n : Occupation) :
    create k (ket n)=(Real.sqrt (n k+1:ℝ):ℂ) • ket (raise k n) := by
  simp [create,ket,Finsupp.linearCombination_single]

theorem destroy_ket (k : Mode) (n : Occupation) :
    destroy k (ket n)=(Real.sqrt (n k:ℝ):ℂ) • ket (lower k n) := by
  simp [destroy,ket,Finsupp.linearCombination_single]

theorem number_ket (k : Mode) (n : Occupation) :
    number k (ket n)=(n k:ℂ) • ket n := by
  simp [number,ket,Finsupp.linearCombination_single]

theorem destroy_vacuum (k : Mode) : destroy k (ket 0)=0 := by
  rw [destroy_ket]
  simp

theorem create_vacuum (k : Mode) : create k (ket 0)=ket (excitation k) := by
  rw [create_ket]
  simp [excitation]

theorem number_vacuum (k : Mode) : number k (ket 0)=0 := by
  rw [number_ket]
  simp

theorem create_destroy_ket (k : Mode) (n : Occupation) :
    create k (destroy k (ket n))=number k (ket n) := by
  rw [destroy_ket,map_smul,create_ket,number_ket,smul_smul]
  by_cases hn : n k=0
  · simp [hn]
  · have hp : 0 < n k := Nat.pos_of_ne_zero hn
    rw [raise_lower k n hp]
    have he : ((lower k n k:ℕ):ℝ)+1=(n k:ℝ) := by
      simp only [lower,Function.update_self]
      rw [Nat.cast_sub (by omega : 1 ≤ n k)]
      norm_num
    rw [he,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast

theorem destroy_create_ket (k : Mode) (n : Occupation) :
    destroy k (create k (ket n))=number k (ket n)+ket n := by
  rw [create_ket,map_smul,destroy_ket,number_ket,smul_smul,lower_raise]
  have he : (raise k n k:ℝ)=(n k:ℝ)+1 := by
    simp [raise]
  rw [he,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  push_cast
  rw [add_smul,one_smul]

theorem create_destroy (k : Mode) : (create k).comp (destroy k)=number k := by
  apply Finsupp.lhom_ext
  intro n c
  have he : Finsupp.single n c=c • ket n := by simp [ket,Finsupp.smul_single]
  rw [he,map_smul,map_smul,LinearMap.comp_apply,create_destroy_ket]

theorem destroy_create (k : Mode) :
    (destroy k).comp (create k)=number k+LinearMap.id := by
  apply Finsupp.lhom_ext
  intro n c
  have he : Finsupp.single n c=c • ket n := by simp [ket,Finsupp.smul_single]
  rw [he,map_smul,map_smul,LinearMap.comp_apply,destroy_create_ket]
  rfl

theorem same_mode_commutator (k : Mode) :
    (destroy k).comp (create k)-(create k).comp (destroy k)=LinearMap.id := by
  rw [destroy_create,create_destroy]
  abel

theorem number_excitation (k l : Mode) :
    number k (ket (excitation l))= (if k=l then ket (excitation l) else 0) := by
  rw [number_ket]
  by_cases h : k=l
  · subst k
    simp [excitation,raise]
  · simp [excitation,raise,Function.update_of_ne h,h]

theorem number_commute (k l : Mode) :
    (number k).comp (number l)=(number l).comp (number k) := by
  apply Finsupp.lhom_ext
  intro n c
  have he : Finsupp.single n c=c • ket n := by simp [ket,Finsupp.smul_single]
  rw [he,map_smul,map_smul]
  simp only [LinearMap.comp_apply,number_ket,map_smul,smul_smul,mul_comm]

def totalNumber : Core →ₗ[ℂ] Core := ∑ k : Mode,number k

theorem total_number_ket (n : Occupation) :
    totalNumber (ket n)= (∑ k : Mode,(n k:ℂ)) • ket n := by
  simp [totalNumber,LinearMap.sum_apply,number_ket,Finset.sum_smul]

theorem total_number_one (k : Mode) : totalNumber (ket (excitation k))=ket (excitation k) := by
  rw [total_number_ket]
  have he : (∑ l : Mode,(excitation k l:ℂ))=1 := by
    rw [Finset.sum_eq_single k]
    · simp [excitation,raise]
    · intro l _ hl
      simp [excitation,raise,Function.update_of_ne hl]
    · simp
  rw [he,one_smul]

def Hamiltonian (hbar : ℝ) (w : Mode → ℝ) : Core →ₗ[ℂ] Core :=
  ∑ k : Mode, ((hbar*w k:ℝ):ℂ) • (number k+(1/2:ℂ) • LinearMap.id)

def energy (hbar : ℝ) (w : Mode → ℝ) (n : Occupation) : ℝ :=
  ∑ k : Mode,hbar*w k*((n k:ℝ)+1/2)

theorem hamiltonian_ket (hbar : ℝ) (w : Mode → ℝ) (n : Occupation) :
    Hamiltonian hbar w (ket n)=(energy hbar w n:ℂ) • ket n := by
  unfold Hamiltonian energy
  push_cast
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.id_apply,number_ket,← add_smul,smul_smul,Finset.sum_smul,Finset.sum_apply]

theorem energy_raise (hbar : ℝ) (w : Mode → ℝ) (n : Occupation) (k : Mode) :
    energy hbar w (raise k n)=energy hbar w n+hbar*w k := by
  unfold energy
  have he : (∑ j : Mode, (hbar*w j*((raise k n j:ℝ)+1/2) -
    hbar*w j*((n j:ℝ)+1/2)))=hbar*w k := by
    rw [Finset.sum_eq_single k]
    · simp [raise] <;> ring
    · intro j _ hj
      simp [raise,Function.update_of_ne hj]
    · simp
  rw [Finset.sum_sub_distrib] at he
  linarith

theorem energy_lower (hbar : ℝ) (w : Mode → ℝ) (n : Occupation) (k : Mode)
    (hn : 0 < n k) : energy hbar w (lower k n)=energy hbar w n-hbar*w k := by
  have he := energy_raise hbar w (lower k n) k
  rw [raise_lower k n hn] at he
  linarith

theorem energy_one (hbar : ℝ) (w : Mode → ℝ) (k : Mode) :
    energy hbar w (excitation k)=energy hbar w 0+hbar*w k :=
  energy_raise hbar w 0 k

theorem hamiltonian_one (hbar : ℝ) (w : Mode → ℝ) (k : Mode) :
    Hamiltonian hbar w (ket (excitation k))=
      ((energy hbar w 0+hbar*w k:ℝ):ℂ) • ket (excitation k) := by
  rw [hamiltonian_ket,energy_one]

def oneSector (c : Mode → ℂ) : Core := ∑ k : Mode,c k • ket (excitation k)

theorem oneSector_coefficient (c : Mode → ℂ) (k : Mode) :
    oneSector c (excitation k)=c k := by
  unfold oneSector
  simp only [Finsupp.sum_apply,Finsupp.smul_apply,ket,Finsupp.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [show excitation j ≠ excitation k from fun h=>hj (excitation_injective h), show excitation k ≠ excitation j from fun h=>hj (excitation_injective h.symm)]
  · simp

theorem oneSector_injective : Function.Injective oneSector := by
  intro c d h
  funext k
  rw [← oneSector_coefficient c k,h,oneSector_coefficient]

theorem oneSector_number (c : Mode → ℂ) : totalNumber (oneSector c)=oneSector c := by
  unfold oneSector
  simp only [map_sum,map_smul,total_number_one]

theorem oneSector_hamiltonian (hbar : ℝ) (w : Mode → ℝ) (c : Mode → ℂ) :
    Hamiltonian hbar w (oneSector c)=oneSector
      (fun k=>((energy hbar w 0+hbar*w k:ℝ):ℂ)*c k) := by
  unfold oneSector
  simp only [map_sum,map_smul,hamiltonian_one,smul_smul,mul_comm]

end Manuscript14.SevenOccupationAlgebra

#print axioms Manuscript14.SevenOccupationAlgebra.raise_lower
#print axioms Manuscript14.SevenOccupationAlgebra.lower_raise
#print axioms Manuscript14.SevenOccupationAlgebra.excitation_injective
#print axioms Manuscript14.SevenOccupationAlgebra.create_ket
#print axioms Manuscript14.SevenOccupationAlgebra.destroy_ket
#print axioms Manuscript14.SevenOccupationAlgebra.number_ket
#print axioms Manuscript14.SevenOccupationAlgebra.destroy_vacuum
#print axioms Manuscript14.SevenOccupationAlgebra.create_vacuum
#print axioms Manuscript14.SevenOccupationAlgebra.number_vacuum
#print axioms Manuscript14.SevenOccupationAlgebra.create_destroy_ket
#print axioms Manuscript14.SevenOccupationAlgebra.destroy_create_ket
#print axioms Manuscript14.SevenOccupationAlgebra.create_destroy
#print axioms Manuscript14.SevenOccupationAlgebra.destroy_create
#print axioms Manuscript14.SevenOccupationAlgebra.same_mode_commutator
#print axioms Manuscript14.SevenOccupationAlgebra.number_excitation
#print axioms Manuscript14.SevenOccupationAlgebra.number_commute
#print axioms Manuscript14.SevenOccupationAlgebra.total_number_ket
#print axioms Manuscript14.SevenOccupationAlgebra.total_number_one
#print axioms Manuscript14.SevenOccupationAlgebra.hamiltonian_ket
#print axioms Manuscript14.SevenOccupationAlgebra.energy_raise
#print axioms Manuscript14.SevenOccupationAlgebra.energy_lower
#print axioms Manuscript14.SevenOccupationAlgebra.energy_one
#print axioms Manuscript14.SevenOccupationAlgebra.hamiltonian_one
#print axioms Manuscript14.SevenOccupationAlgebra.oneSector_coefficient
#print axioms Manuscript14.SevenOccupationAlgebra.oneSector_injective
#print axioms Manuscript14.SevenOccupationAlgebra.oneSector_number
#print axioms Manuscript14.SevenOccupationAlgebra.oneSector_hamiltonian
