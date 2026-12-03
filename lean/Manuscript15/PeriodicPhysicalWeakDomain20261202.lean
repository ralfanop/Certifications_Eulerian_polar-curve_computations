import Manuscript15.PeriodicWeakFourierDomain20261202

noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace
namespace Manuscript15.PeriodicPhysicalWeakDomain20261202
open Manuscript15.PeriodicFourierMultiplier20261201
open Manuscript15.PeriodicFourierSobolev20261201
open Manuscript15.PeriodicFourierDerivative20261202
open Manuscript15.PeriodicWeakFourierDomain20261202

variable (T : ℝ) [Fact (0 < T)]

def c : ℂ := ((2*Real.pi/T:ℝ):ℂ)

theorem c_ne_zero : c T ≠ 0 := by
  have ht : 0 < T := Fact.out
  unfold c
  exact_mod_cast (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ht.ne')

def physicalModes (u v : CircleL2 T) : Prop :=
  ∀ n : ℤ, fourierEquiv T v n = c T * (Complex.I*(n:ℂ)*fourierEquiv T u n)

theorem repr_smul (r : ℂ) (u : CircleL2 T) (n : ℤ) :
    fourierEquiv T (r • u) n = r * fourierEquiv T u n := by
  rw [map_smul]
  rfl

theorem physicalModes_angular (u v : CircleL2 T) :
    physicalModes T u v ↔ weakModes T u ((c T)⁻¹ • v) := by
  constructor
  · intro h n
    rw [repr_smul,h n,← mul_assoc,inv_mul_cancel₀ (c_ne_zero T),one_mul]
  · intro h n
    have hh := h n
    rw [repr_smul] at hh
    calc
      _ = c T*((c T)⁻¹*fourierEquiv T v n) := by
        rw [← mul_assoc,mul_inv_cancel₀ (c_ne_zero T),one_mul]
      _ = _ := by rw [hh]

theorem physicalModes_graph (u v : CircleL2 T) :
    physicalModes T u v ↔ ∃ f : Seq, inclusion T f = u ∧ physicalDerivative T f = v := by
  rw [physicalModes_angular,weakModes_graph]
  constructor
  · rintro ⟨f,hf,hd⟩
    refine ⟨f,hf,?_⟩
    change c T • angularDerivative T f = v
    rw [hd,smul_smul,mul_inv_cancel₀ (c_ne_zero T),one_smul]
  · rintro ⟨f,hf,hd⟩
    refine ⟨f,hf,?_⟩
    change c T • angularDerivative T f = v at hd
    rw [← hd,smul_smul,inv_mul_cancel₀ (c_ne_zero T),one_smul]

theorem physicalModes_exists (u : CircleL2 T) :
    (∃ v : CircleL2 T, physicalModes T u v) ↔ spectralH1 T u := by
  constructor
  · rintro ⟨v,h⟩
    exact weakModes_domain T u _ ((physicalModes_angular T u v).1 h)
  · intro h
    obtain ⟨f,hf⟩ := (inclusion_range T u).2 h
    exact ⟨physicalDerivative T f,(physicalModes_graph T u _).2 ⟨f,hf,rfl⟩⟩

theorem physicalModes_unique (u v w : CircleL2 T)
    (hv : physicalModes T u v) (hw : physicalModes T u w) : v=w := by
  apply (fourierEquiv T).injective
  ext n
  exact (hv n).trans (hw n).symm

end Manuscript15.PeriodicPhysicalWeakDomain20261202
#print axioms Manuscript15.PeriodicPhysicalWeakDomain20261202.c_ne_zero
#print axioms Manuscript15.PeriodicPhysicalWeakDomain20261202.repr_smul
#print axioms Manuscript15.PeriodicPhysicalWeakDomain20261202.physicalModes_angular
#print axioms Manuscript15.PeriodicPhysicalWeakDomain20261202.physicalModes_graph
#print axioms Manuscript15.PeriodicPhysicalWeakDomain20261202.physicalModes_exists
#print axioms Manuscript15.PeriodicPhysicalWeakDomain20261202.physicalModes_unique
