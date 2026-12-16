import SpecialImaginaryPoint.EulerianJacobiSpectral
import SpecialImaginaryPoint.SevenLoopMagnetoinductive
import Mathlib

/-! Author archive SHA256 95e1295e24ef0bbb9c42583ce4735b966bb60bf322317c71dff37cceaaa83a99.
Example 8.7: actual seven-mode synthesis, inductance and finite occupation
core. Reuse the certified Jacobi eigenvectors, rather than proving the
classical path spectrum again. The occupation representation is an
algebraic quantized model, not a proof of the full CCR/Fock completion. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.SevenModeQuantization
open M14.EulerianSpin Matrix
open scoped BigOperators

abbrev Mode := Fin 7
abbrev Current := Mode → ℝ
abbrev Occupation := Mode → ℕ

def u (k : Mode) : Current := jacobiSine 7 k
def eig (k : Mode) : ℝ := 2*Real.cos (jacobiAngle 7 k)
def mass (k : Mode) : ℝ := ∑ i, (u k i)^2
def synthesis (a : Current) : Current := fun i => ∑ k, a k*u k i

theorem mass_positive (k : Mode) : 0 < mass k := by
  have hn : u k ≠ 0 := jacobiSine_nonzero 7 k
  have hp : ∃ i, u k i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := hp
  unfold mass
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem modal_dot (k : Mode) (a : Current) :
    (∑ i, u k i*synthesis a i) = mass k*a k := by
  classical
  calc
    _ = ∑ l : Mode, a l*(∑ i : Mode,u k i*u l i) := by
      simp only [synthesis,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = a k*(∑ i : Mode,u k i*u k i) := by
      apply Finset.sum_eq_single k
      · intro l _ hl
        have h : (∑ i : Mode,u k i*u l i) = 0 :=
          jacobiSine_orthogonal 7 k l (Ne.symm hl)
        rw [h,mul_zero]
      · simp
    _ = _ := by
      unfold mass
      simp only [pow_two]
      ring

theorem synthesis_injective : Function.Injective synthesis := by
  intro a b h
  funext k
  have h1 := modal_dot k a
  have h2 := modal_dot k b
  rw [h] at h1
  exact mul_left_cancel₀ (mass_positive k).ne' (h1.symm.trans h2)

def synthesisLinear : Current →ₗ[ℝ] Current where
  toFun := synthesis
  map_add' a b := by
    funext i
    simp [synthesis,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext i
    simp only [synthesis,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem synthesis_surjective : Function.Surjective synthesis :=
  LinearMap.surjective_of_injective (f:=synthesisLinear) synthesis_injective

def analysis (v : Current) : Current := fun k => (∑ i,u k i*v i)/mass k

theorem analysis_synthesis (a : Current) : analysis (synthesis a)=a := by
  funext k
  change (∑ i,u k i*synthesis a i)/mass k=a k
  rw [modal_dot]
  field_simp [(mass_positive k).ne']

theorem synthesis_analysis (v : Current) : synthesis (analysis v)=v := by
  obtain ⟨a,rfl⟩ := synthesis_surjective v
  rw [analysis_synthesis]

theorem classical_current_unique (v : Current) : ∃! a : Current, synthesis a=v := by
  refine ⟨analysis v,synthesis_analysis v,?_⟩
  intro a ha
  exact synthesis_injective (ha.trans (synthesis_analysis v).symm)

def inductance (L M : ℝ) : Current →ₗ[ℝ] Current :=
  L • LinearMap.id + (2*M) • (finiteJacobi 7).mulVecLin

def modalL (L M : ℝ) (k : Mode) : ℝ := L+M*eig k

theorem inductance_mode (L M : ℝ) (k : Mode) :
    inductance L M (u k) = modalL L M k • u k := by
  have h := finiteJacobi_eigenvector 7 k
  change (finiteJacobi 7).mulVecLin (u k)=Real.cos (jacobiAngle 7 k) • u k at h
  simp only [inductance,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,h]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,modalL,eig]
  ring

theorem synthesis_sum (a : Current) : synthesis a=∑ k,a k • u k := by
  funext i
  simp [synthesis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem inductance_synthesis (L M : ℝ) (a : Current) :
    inductance L M (synthesis a)=synthesis (fun k=>modalL L M k*a k) := by
  rw [synthesis_sum,map_sum,synthesis_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,inductance_mode,smul_smul,mul_comm]

theorem inductance_diagonal (L M : ℝ) (v : Current) :
    analysis (inductance L M v)=fun k=>modalL L M k*analysis v k := by
  conv_lhs => rw [← synthesis_analysis v,inductance_synthesis,analysis_synthesis]

theorem current_pairing (a b : Current) :
    (∑ i,synthesis a i*synthesis b i)=∑ k,mass k*a k*b k := by
  calc
    _ = ∑ k : Mode,a k*(∑ i : Mode,u k i*synthesis b i) := by
      calc
        _ = ∑ i : Mode, (∑ k : Mode, a k*u k i)*synthesis b i := rfl
        _ = ∑ i : Mode, ∑ k : Mode, (a k*u k i)*synthesis b i := by
          simp only [Finset.sum_mul]
        _ = ∑ k : Mode, ∑ i : Mode, (a k*u k i)*synthesis b i := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [modal_dot]
      ring

theorem inductive_energy (L M : ℝ) (a : Current) :
    (∑ i,synthesis a i*inductance L M (synthesis a) i)=
      ∑ k,mass k*modalL L M k*(a k)^2 := by
  rw [inductance_synthesis,current_pairing]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem positive_inductance (L M : ℝ) (hp : ∀ k,0 < modalL L M k)
    (v : Current) (hv : v≠0) : 0<∑ i,v i*inductance L M v i := by
  obtain ⟨a,rfl⟩ := synthesis_surjective v
  rw [inductive_energy]
  have ha : ∃ k,a k≠0 := by
    by_contra! h
    have hz : a=0 := funext h
    apply hv
    rw [hz]
    funext i
    simp [synthesis]
  obtain ⟨k,hk⟩ := ha
  exact Finset.sum_pos' (fun j _=>mul_nonneg
    (mul_pos (mass_positive j) (hp j)).le (sq_nonneg _))
    ⟨k,Finset.mem_univ _,mul_pos (mul_pos (mass_positive k) (hp k)) (sq_pos_of_ne_zero hk)⟩

theorem positive_inductance_iff (L M : ℝ) :
    (∀ v : Current,v≠0 → 0<∑ i,v i*inductance L M v i) ↔ ∀ k,0 < modalL L M k := by
  constructor
  · intro h k
    have hp := h (u k) (jacobiSine_nonzero 7 k)
    rw [inductance_mode] at hp
    have he : (∑ i,u k i*(modalL L M k • u k) i)=modalL L M k*mass k := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [he] at hp
    exact pos_of_mul_pos_left hp (mass_positive k).le
  · intro h v hv
    exact positive_inductance L M h v hv

def frequency (L C M : ℝ) (k : Mode) : ℝ := 1/Real.sqrt (C*modalL L M k)

theorem frequency_positive (L C M : ℝ) (hC : 0<C) (hp : ∀ k,0 < modalL L M k)
    (k : Mode) : 0<frequency L C M k :=
  one_div_pos.mpr (Real.sqrt_pos.2 (mul_pos hC (hp k)))

theorem frequency_dispersion (L C M : ℝ) (hC : 0<C)
    (hp : ∀ k,0 < modalL L M k) (k : Mode) :
    Manuscript14.SevenLoop.reactanceMode L C M (frequency L C M k) (eig k)=0 :=
  Manuscript14.SevenLoop.natural_frequency L C M (eig k) hC (hp k)

theorem frequency_inductance (L C M : ℝ) (hC : 0<C)
    (hp : ∀ k,0 < modalL L M k) (k : Mode) :
    (frequency L C M k)^2*C*modalL L M k=1 := by
  have h := frequency_dispersion L C M hC hp k
  unfold Manuscript14.SevenLoop.reactanceMode at h
  unfold modalL
  linear_combination h

theorem frequency_injective (L C M : ℝ) (hC : 0<C)
    (hp : ∀ k,0 < modalL L M k) (hM : M≠0) : Function.Injective (frequency L C M) := by
  intro k l h
  have h1 := frequency_inductance L C M hC hp k
  have h2 := frequency_inductance L C M hC hp l
  rw [h] at h1
  have hn : (frequency L C M l)^2*C ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (frequency_positive L C M hC hp l).ne') hC.ne'
  have hl := mul_left_cancel₀ hn (h1.trans h2.symm)
  unfold modalL eig at hl
  have he : M*(2*(Real.cos (jacobiAngle 7 k)-Real.cos (jacobiAngle 7 l)))=0 := by
    linear_combination hl
  have hz := (mul_eq_zero.mp he).resolve_left hM
  apply jacobiEigenvalue_injective 7
  linarith

def vacuumEnergy (hbar : ℝ) (w : Mode → ℝ) : ℝ := ∑ k,hbar*w k/2
def excitationEnergy (hbar : ℝ) (w : Mode → ℝ) (n : Occupation) : ℝ :=
  ∑ k,hbar*w k*((n k:ℝ)+1/2)
def oneOccupation (k : Mode) : Occupation := fun j=>if j=k then 1 else 0

theorem energy_split (hbar : ℝ) (w : Mode → ℝ) (n : Occupation) :
    excitationEnergy hbar w n=vacuumEnergy hbar w+∑ k,hbar*w k*(n k:ℝ) := by
  unfold excitationEnergy vacuumEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem vacuum_energy (hbar : ℝ) (w : Mode → ℝ) :
    excitationEnergy hbar w (0 : Occupation)=vacuumEnergy hbar w := by
  rw [energy_split]
  simp

theorem one_excitation_energy (hbar : ℝ) (w : Mode → ℝ) (k : Mode) :
    excitationEnergy hbar w (oneOccupation k)=vacuumEnergy hbar w+hbar*w k := by
  rw [energy_split]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [oneOccupation]
  · intro j _ hj
    simp [oneOccupation,hj]
  · simp

theorem vacuum_unique (hbar : ℝ) (w : Mode → ℝ) (hh : 0<hbar)
    (hw : ∀ k,0<w k) (n : Occupation) :
    excitationEnergy hbar w n=vacuumEnergy hbar w ↔ n=0 := by
  rw [energy_split]
  constructor
  · intro he
    have hz : (∑ k,hbar*w k*(n k:ℝ))=0 := by linarith
    funext k
    have hk : hbar*w k*(n k:ℝ)=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (mul_pos hh (hw j)).le (Nat.cast_nonneg _))).1 hz k (Finset.mem_univ _)
    have hn := (mul_eq_zero.mp hk).resolve_left (mul_pos hh (hw k)).ne'
    exact_mod_cast hn
  · rintro rfl
    simp

def oneState (k : Mode) : Mode → ℂ := fun j=>if j=k then 1 else 0
def oneHamiltonian (hbar : ℝ) (w : Mode → ℝ) (v : Mode → ℂ) : Mode → ℂ :=
  fun k => (excitationEnergy hbar w (oneOccupation k):ℂ)*v k

theorem one_state_expansion (c : Mode → ℂ) : (∑ k,c k • oneState k)=c := by
  classical
  funext j
  simp [oneState,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem one_hamiltonian_eigenvector (hbar : ℝ) (w : Mode → ℝ) (k : Mode) :
    oneHamiltonian hbar w (oneState k)=
      ((vacuumEnergy hbar w+hbar*w k:ℝ):ℂ) • oneState k := by
  funext j
  by_cases h : j=k
  · subst j
    simp [oneHamiltonian,oneState,one_excitation_energy]
  · simp [oneHamiltonian,oneState,h]

theorem one_energy_expectation (hbar : ℝ) (w : Mode → ℝ) (c : Mode → ℂ) :
    (∑ k,(star (c k)*oneHamiltonian hbar w c k).re)=
      ∑ k,(vacuumEnergy hbar w+hbar*w k)*‖c k‖^2 := by
  apply Finset.sum_congr rfl
  intro k _
  unfold oneHamiltonian
  rw [one_excitation_energy]
  have he : star (c k)*((vacuumEnergy hbar w+hbar*w k:ℝ):ℂ)*c k =
      ((vacuumEnergy hbar w+hbar*w k:ℝ):ℂ)*(star (c k)*c k) := by ring
  rw [← mul_assoc,he]
  simp [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.sq_norm,Complex.normSq_apply] <;> ring

theorem normalized_energy (hbar : ℝ) (w : Mode → ℝ) (c : Mode → ℂ)
    (hc : (∑ k,‖c k‖^2)=1) :
    (∑ k,(star (c k)*oneHamiltonian hbar w c k).re)=
      vacuumEnergy hbar w+∑ k,hbar*w k*‖c k‖^2 := by
  rw [one_energy_expectation]
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hc,mul_one]

theorem quantum_distinct_gaps (L C M hbar : ℝ) (hC : 0<C)
    (hp : ∀ k,0 < modalL L M k) (hM : M≠0) (hh : hbar≠0) :
    Function.Injective (fun k => excitationEnergy hbar (frequency L C M) (oneOccupation k)) := by
  intro k l he
  simp only [one_excitation_energy] at he
  apply frequency_injective L C M hC hp hM
  exact mul_left_cancel₀ hh (add_left_cancel he)

end Manuscript14.SevenModeQuantization

#print axioms Manuscript14.SevenModeQuantization.mass_positive
#print axioms Manuscript14.SevenModeQuantization.modal_dot
#print axioms Manuscript14.SevenModeQuantization.synthesis_injective
#print axioms Manuscript14.SevenModeQuantization.synthesis_surjective
#print axioms Manuscript14.SevenModeQuantization.analysis_synthesis
#print axioms Manuscript14.SevenModeQuantization.synthesis_analysis
#print axioms Manuscript14.SevenModeQuantization.classical_current_unique
#print axioms Manuscript14.SevenModeQuantization.inductance_mode
#print axioms Manuscript14.SevenModeQuantization.synthesis_sum
#print axioms Manuscript14.SevenModeQuantization.inductance_synthesis
#print axioms Manuscript14.SevenModeQuantization.inductance_diagonal
#print axioms Manuscript14.SevenModeQuantization.current_pairing
#print axioms Manuscript14.SevenModeQuantization.inductive_energy
#print axioms Manuscript14.SevenModeQuantization.positive_inductance
#print axioms Manuscript14.SevenModeQuantization.positive_inductance_iff
#print axioms Manuscript14.SevenModeQuantization.frequency_positive
#print axioms Manuscript14.SevenModeQuantization.frequency_dispersion
#print axioms Manuscript14.SevenModeQuantization.frequency_inductance
#print axioms Manuscript14.SevenModeQuantization.frequency_injective
#print axioms Manuscript14.SevenModeQuantization.energy_split
#print axioms Manuscript14.SevenModeQuantization.vacuum_energy
#print axioms Manuscript14.SevenModeQuantization.one_excitation_energy
#print axioms Manuscript14.SevenModeQuantization.vacuum_unique
#print axioms Manuscript14.SevenModeQuantization.one_state_expansion
#print axioms Manuscript14.SevenModeQuantization.one_hamiltonian_eigenvector
#print axioms Manuscript14.SevenModeQuantization.one_energy_expectation
#print axioms Manuscript14.SevenModeQuantization.normalized_energy
#print axioms Manuscript14.SevenModeQuantization.quantum_distinct_gaps
