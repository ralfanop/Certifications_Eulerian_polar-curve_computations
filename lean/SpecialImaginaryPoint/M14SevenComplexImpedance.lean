import SpecialImaginaryPoint.EulerianJacobiNormalization
import SpecialImaginaryPoint.SevenLoopMagnetoinductive
import Mathlib

/-! Example 8.7, actual complex forced currents for the ideal seven-loop
line. Reuse the certified normalized Jacobi basis. Construct the
impedance, the modal inverse away from resonance and the exact
solvability condition at resonance. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.SevenComplexImpedance
open M14.EulerianSpin Matrix
open scoped BigOperators
abbrev Mode := Fin 7
abbrev Current := Mode → ℂ
abbrev Mat := Matrix Mode Mode ℂ

def u (k : Mode) : Current := fun i => (normalizedJacobiSine 7 k i:ℂ)
def coeff (v : Current) (k : Mode) : ℂ := ∑ i,u k i*v i
def expand (c : Current) : Current := fun i=>∑ k,u k i*c k

theorem coeff_basis (k l : Mode) : coeff (u l) k=if k=l then 1 else 0 := by
  have h := normalizedJacobi_dot 7 k l
  unfold dotProduct at h
  unfold coeff u
  have hc := congrArg (fun x : ℝ => (x:ℂ)) h
  push_cast at hc
  by_cases hkl : k=l <;> simpa [hkl] using hc

theorem resolution (i j : Mode) : (∑ k : Mode,u k i*u k j)=if i=j then 1 else 0 := by
  have h := normalizedJacobi_resolution 7 i j
  unfold u
  have hc := congrArg (fun x : ℝ => (x:ℂ)) h
  push_cast at hc
  by_cases hij : i=j <;> simpa [hij] using hc

theorem expand_coeff (v : Current) : expand (coeff v)=v := by
  classical
  funext i
  calc
    expand (coeff v) i = ∑ j : Mode,(∑ k : Mode,u k i*u k j)*v j := by
      unfold expand coeff
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = v i := by simp [resolution,ite_mul]

theorem coeff_expand (c : Current) : coeff (expand c)=c := by
  classical
  funext k
  calc
    coeff (expand c) k = ∑ l : Mode,coeff (u l) k*c l := by
      unfold coeff expand
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = c k := by simp [coeff_basis,ite_mul]

def eig (k : Mode) : ℝ := 2*Real.cos (jacobiAngle 7 k)

def adj : Mat := (2 • finiteJacobi 7).map (fun t : ℝ=>(t:ℂ))

theorem adj_mode (k : Mode) : adj *ᵥ u k=(eig k:ℂ) • u k := by
  funext i
  have h := congrFun (normalizedJacobi_eigenvector 7 k) i
  change (∑ j : Mode,finiteJacobi 7 i j*normalizedJacobiSine 7 k j)=_ at h
  simp only [Pi.smul_apply,smul_eq_mul] at h
  unfold adj eig u
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  norm_num
  have he := congrArg (fun x : ℝ => (x:ℂ)) h
  push_cast at he ⊢
  calc
    _ = (2:ℂ)*(∑ j : Mode,(finiteJacobi 7 i j:ℂ)*(normalizedJacobiSine 7 k j:ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [he]; ring

def Z (L C M ω : ℝ) : Mat :=
  (Complex.I*((ω*L-1/(ω*C):ℝ):ℂ)) • 1 +
    (Complex.I*((ω*M:ℝ):ℂ)) • adj

def modalZ (L C M ω : ℝ) (k : Mode) : ℂ :=
  Complex.I*((ω*L-1/(ω*C)+ω*M*eig k:ℝ):ℂ)

theorem impedance_mode (L C M ω : ℝ) (k : Mode) :
    Z L C M ω *ᵥ u k=modalZ L C M ω k • u k := by
  rw [Z,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,adj_mode]
  funext i
  simp only [modalZ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem impedance_expand (L C M ω : ℝ) (c : Current) :
    Z L C M ω *ᵥ expand c=expand (fun k=>modalZ L C M ω k*c k) := by
  have he : expand c=∑ k : Mode,c k • u k := by
    funext i
    simp [expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have he' : expand (fun k=>modalZ L C M ω k*c k)=
      ∑ k : Mode,(modalZ L C M ω k*c k) • u k := by
    funext i
    simp [expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,he',← Matrix.mulVecLin_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,Matrix.mulVecLin_apply,impedance_mode,smul_smul,mul_comm]

theorem impedance_coeff (L C M ω : ℝ) (v : Current) :
    coeff (Z L C M ω *ᵥ v)=fun k=>modalZ L C M ω k*coeff v k := by
  conv_lhs => rw [← expand_coeff v,impedance_expand,coeff_expand]

theorem equation_iff (L C M ω : ℝ) (v b : Current) :
    Z L C M ω *ᵥ v=b ↔ ∀ k,modalZ L C M ω k*coeff v k=coeff b k := by
  constructor
  · intro h k
    have he := congrFun (impedance_coeff L C M ω v) k
    rw [h] at he
    exact he.symm
  · intro h
    have he : coeff (Z L C M ω *ᵥ v)=coeff b := by
      rw [impedance_coeff]
      exact funext h
    rw [← expand_coeff (Z L C M ω *ᵥ v),he,expand_coeff]

theorem modal_zero_iff (L C M ω : ℝ) (hC : C≠0) (hω : ω≠0) (k : Mode) :
    modalZ L C M ω k=0 ↔ Manuscript14.SevenLoop.reactanceMode L C M ω (eig k)=0 := by
  unfold modalZ Manuscript14.SevenLoop.reactanceMode
  rw [mul_eq_zero]
  simp only [Complex.I_ne_zero,false_or,Complex.ofReal_eq_zero]
  have he : (ω*C)*(ω*L-1/(ω*C)+ω*M*eig k)=
      (ω^2*L*C-1)+ω^2*M*C*eig k := by
    field_simp [hω,hC] <;> ring
  rw [← he,mul_eq_zero]
  simp [hω,hC]

def response (L C M ω : ℝ) (b : Current) : Current :=
  expand (fun k=>coeff b k/modalZ L C M ω k)

theorem response_coeff (L C M ω : ℝ) (b : Current) :
    coeff (response L C M ω b)=fun k=>coeff b k/modalZ L C M ω k :=
  coeff_expand _

theorem response_solves (L C M ω : ℝ) (hn : ∀ k,modalZ L C M ω k≠0) (b : Current) :
    Z L C M ω *ᵥ response L C M ω b=b := by
  apply (equation_iff L C M ω _ b).2
  intro k
  rw [response_coeff]
  field_simp [hn k]

theorem response_unique (L C M ω : ℝ) (hn : ∀ k,modalZ L C M ω k≠0)
    (v b : Current) (hv : Z L C M ω *ᵥ v=b) :
    v=response L C M ω b := by
  have h := (equation_iff L C M ω v b).1 hv
  have he : coeff v=coeff (response L C M ω b) := by
    rw [response_coeff]
    funext k
    apply (eq_div_iff (hn k)).2
    rw [mul_comm,h k]
  rw [← expand_coeff v,he,expand_coeff]

theorem forced_exists_unique (L C M ω : ℝ) (hn : ∀ k,modalZ L C M ω k≠0) (b : Current) :
    ∃! v : Current,Z L C M ω *ᵥ v=b :=
  ⟨response L C M ω b,response_solves L C M ω hn b,
    fun v hv=>response_unique L C M ω hn v b hv⟩

theorem resonant_compatibility (L C M ω : ℝ) (b : Current) :
    (∃ v : Current,Z L C M ω *ᵥ v=b) ↔
      ∀ k,modalZ L C M ω k=0 → coeff b k=0 := by
  constructor
  · rintro ⟨v,hv⟩ k hk
    have he := (equation_iff L C M ω v b).1 hv k
    rw [hk,zero_mul] at he
    exact he.symm
  · intro hb
    refine ⟨response L C M ω b,(equation_iff L C M ω _ b).2 ?_⟩
    intro k
    rw [response_coeff]
    by_cases h : modalZ L C M ω k=0
    · rw [h,zero_mul,hb k h]
    · field_simp [h]

theorem resonant_mode_kernel (L C M ω : ℝ) (k : Mode)
    (hk : modalZ L C M ω k=0) : Z L C M ω *ᵥ u k=0 := by
  rw [impedance_mode,hk,zero_smul]

theorem resonant_mode_nonzero (k : Mode) : u k≠0 := by
  intro h
  have he := coeff_basis k k
  rw [h] at he
  simp [coeff] at he

theorem nonresonant_kernel_trivial (L C M ω : ℝ) (hn : ∀ k,modalZ L C M ω k≠0)
    (v : Current) (hv : Z L C M ω *ᵥ v=0) : v=0 := by
  have h := (equation_iff L C M ω v 0).1 hv
  have he : coeff v=0 := by
    funext k
    apply (mul_eq_zero.mp ?_).resolve_left (hn k)
    simpa [coeff] using h k
  rw [← expand_coeff v,he]
  funext i
  simp [expand]

theorem single_resonance_kernel (L C M ω : ℝ) (k : Mode)
    (hk : modalZ L C M ω k=0)
    (hn : ∀ l, l≠k → modalZ L C M ω l≠0) (v : Current) :
    Z L C M ω *ᵥ v=0 ↔ ∃ a : ℂ,v=a • u k := by
  constructor
  · intro hv
    have h := (equation_iff L C M ω v 0).1 hv
    refine ⟨coeff v k,?_⟩
    conv_lhs => rw [← expand_coeff v]
    funext i
    unfold expand
    rw [Finset.sum_eq_single k]
    · simp [Pi.smul_apply,smul_eq_mul,mul_comm]
    · intro l _ hl
      have hz : coeff v l=0 := (mul_eq_zero.mp (by simpa [coeff] using h l)).resolve_left (hn l hl)
      rw [hz,mul_zero]
    · simp
  · rintro ⟨a,rfl⟩
    rw [Matrix.mulVec_smul,resonant_mode_kernel L C M ω k hk,smul_zero]

def transfer (L C M ω : ℝ) : Mat := fun i j=>
  ∑ k : Mode,u k i*u k j/modalZ L C M ω k

theorem transfer_apply (L C M ω : ℝ) (b : Current) :
    transfer L C M ω *ᵥ b=response L C M ω b := by
  funext i
  change (∑ j : Mode,(∑ k : Mode,u k i*u k j/modalZ L C M ω k)*b j)=_
  unfold response expand coeff
  simp only [Finset.sum_mul,Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem transfer_symmetric (L C M ω : ℝ) : (transfer L C M ω)ᵀ=transfer L C M ω := by
  ext i j
  change (∑ k : Mode,u k j*u k i/modalZ L C M ω k) = ∑ k : Mode,u k i*u k j/modalZ L C M ω k
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem transfer_right_inverse (L C M ω : ℝ) (hn : ∀ k,modalZ L C M ω k≠0) :
    Z L C M ω*transfer L C M ω=1 := by
  ext i j
  have he := congrFun (response_solves L C M ω hn (Pi.single j 1)) i
  rw [← transfer_apply,Matrix.mulVec_mulVec] at he
  simpa [Matrix.mulVec, dotProduct,Pi.single_apply,Matrix.one_apply] using he

theorem impedance_symmetric (L C M ω : ℝ) : (Z L C M ω)ᵀ=Z L C M ω := by
  unfold Z adj
  rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one]
  congr 2
  ext i j
  simp only [Matrix.transpose_apply,Matrix.map_apply,Matrix.smul_apply]
  have h := congrFun (congrFun (finiteJacobi_symmetric 7) i) j
  change finiteJacobi 7 j i=finiteJacobi 7 i j at h
  rw [h]

theorem transfer_left_inverse (L C M ω : ℝ) (hn : ∀ k,modalZ L C M ω k≠0) :
    transfer L C M ω*Z L C M ω=1 := by
  have h := congrArg Matrix.transpose (transfer_right_inverse L C M ω hn)
  simpa only [Matrix.transpose_mul,transfer_symmetric,impedance_symmetric,Matrix.transpose_one] using h

end Manuscript14.SevenComplexImpedance

#print axioms Manuscript14.SevenComplexImpedance.u
#print axioms Manuscript14.SevenComplexImpedance.coeff
#print axioms Manuscript14.SevenComplexImpedance.expand
#print axioms Manuscript14.SevenComplexImpedance.coeff_basis
#print axioms Manuscript14.SevenComplexImpedance.resolution
#print axioms Manuscript14.SevenComplexImpedance.expand_coeff
#print axioms Manuscript14.SevenComplexImpedance.coeff_expand
#print axioms Manuscript14.SevenComplexImpedance.eig
#print axioms Manuscript14.SevenComplexImpedance.adj
#print axioms Manuscript14.SevenComplexImpedance.adj_mode
#print axioms Manuscript14.SevenComplexImpedance.Z
#print axioms Manuscript14.SevenComplexImpedance.modalZ
#print axioms Manuscript14.SevenComplexImpedance.impedance_mode
#print axioms Manuscript14.SevenComplexImpedance.impedance_expand
#print axioms Manuscript14.SevenComplexImpedance.impedance_coeff
#print axioms Manuscript14.SevenComplexImpedance.equation_iff
#print axioms Manuscript14.SevenComplexImpedance.modal_zero_iff
#print axioms Manuscript14.SevenComplexImpedance.response
#print axioms Manuscript14.SevenComplexImpedance.response_coeff
#print axioms Manuscript14.SevenComplexImpedance.response_solves
#print axioms Manuscript14.SevenComplexImpedance.response_unique
#print axioms Manuscript14.SevenComplexImpedance.forced_exists_unique
#print axioms Manuscript14.SevenComplexImpedance.resonant_compatibility
#print axioms Manuscript14.SevenComplexImpedance.resonant_mode_kernel
#print axioms Manuscript14.SevenComplexImpedance.resonant_mode_nonzero
#print axioms Manuscript14.SevenComplexImpedance.nonresonant_kernel_trivial
#print axioms Manuscript14.SevenComplexImpedance.single_resonance_kernel
#print axioms Manuscript14.SevenComplexImpedance.transfer
#print axioms Manuscript14.SevenComplexImpedance.transfer_apply
#print axioms Manuscript14.SevenComplexImpedance.transfer_symmetric
#print axioms Manuscript14.SevenComplexImpedance.transfer_right_inverse
#print axioms Manuscript14.SevenComplexImpedance.impedance_symmetric
#print axioms Manuscript14.SevenComplexImpedance.transfer_left_inverse
