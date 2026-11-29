import Manuscript15.QuarticSchemeRamification20261128

/-! Prime-ideal cover and explicit overlap equations for the degree-two
homogeneous map. The scheme gluing and geometric Riemann-Hurwitz
construction are treated in the accompanying mathematical proof. -/

noncomputable section
namespace Manuscript15.GlobalQuarticCover20261129
open Manuscript15.QuarticSchemeRamification20261128

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem prime_chart_cover (P : Ideal (ConeRing 0 1)) [P.IsPrime]
    (hA : coneImage 0 ∈ P) (hC : coneImage 2 ∈ P) :
    ∀ i : Fin 4, cx 0 1 i ∈ P := by
  let Q := Ideal.Quotient.mk P
  let a := Q (cx 0 1 0)
  let b := Q (cx 0 1 1)
  let c := Q (cx 0 1 2)
  let d := Q (cx 0 1 3)
  have h2 : (2 : ConeRing 0 1 ⧸ P) ≠ 0 := by
    let j : ℂ →+* (ConeRing 0 1 ⧸ P) :=
      Q.comp ((Ideal.Quotient.mk (coneIdeal 0 1)).comp MvPolynomial.C)
    intro he
    have hj : j (2:ℂ)=j 0 := by
      rw [map_ofNat,map_zero]
      exact he
    have h := j.injective hj
    norm_num at h
  have hrel := cone_ring_relations 0 1
  have hbc : b^2=a*c := by
    have he := congrArg (fun x : ConeRing 0 1 => Q x) hrel.1
    simp only [map_pow,map_mul] at he
    exact he
  have hd : d^2=a^2+c^2 := by
    have h0 : cc 0 1 0=0 := by simp [cc]
    have h1 : cc 0 1 1=1 := by simp [cc]
    have he : cx 0 1 3^2=cx 0 1 0^2+cx 0 1 2^2 := by
      simpa [h0,h1] using hrel.2
    have he' := congrArg (fun x : ConeRing 0 1 => Q x) he
    simp only [map_pow,map_add] at he'
    exact he'
  have ha : (a-c)^2=0 := by
    have he := (Ideal.Quotient.eq_zero_iff_mem (I := P)).2 hA
    change Q ((cx 0 1 0-cx 0 1 2)^2)=0 at he
    rw [map_pow,map_sub] at he
    exact he
  have hc : 2*b^2=0 := by
    have he := (Ideal.Quotient.eq_zero_iff_mem (I := P)).2 hC
    change Q (2*cx 0 1 1^2)=0 at he
    rw [map_mul,map_ofNat,map_pow] at he
    exact he
  obtain ⟨ha,hb,hc,hd⟩ := no_basepoint_over_domain a b c d h2 hbc hd ha hc
  intro i
  apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).1
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem projective_chart_cover (P : Ideal (ConeRing 0 1)) [P.IsPrime]
    (h : ∃ i : Fin 4, cx 0 1 i ∉ P) :
    coneImage 0 ∉ P ∨ coneImage 2 ∉ P := by
  by_contra! hn
  obtain ⟨i,hi⟩ := h
  exact hi (prime_chart_cover P hn.1 hn.2 i)

section Overlap
variable {R : Type*} [Field R]

theorem ratio_transition (A B C D : R) (hA : A ≠ 0) (hC : C ≠ 0)
    (h : B^2=A*C) :
    (-B/A)*(-B/C)=1 ∧ (D/A)*(-B/C)^2=D/C := by
  constructor
  · field_simp [hA,hC] <;> linear_combination h
  · field_simp [hA,hC] <;> linear_combination D*h

theorem quartic_chart_transition (p q t y : R) (ht : t ≠ 0)
    (h : y^2=t^4+p*t^2+q) :
    (y/t^2)^2=1+p*(t⁻¹)^2+q*(t⁻¹)^4 := by
  rw [div_pow,h]
  field_simp [ht] <;> ring

theorem generic_fibre_polynomial (s z t : R) (ht : 1-t^2 ≠ 0) :
    z=s*t/(1-t^2) ↔ z*t^2+s*t-z=0 := by
  rw [eq_div_iff ht]
  constructor <;> intro h <;> linear_combination -h

end Overlap

end Manuscript15.GlobalQuarticCover20261129

#print axioms Manuscript15.GlobalQuarticCover20261129.prime_chart_cover
#print axioms Manuscript15.GlobalQuarticCover20261129.projective_chart_cover
#print axioms Manuscript15.GlobalQuarticCover20261129.ratio_transition
#print axioms Manuscript15.GlobalQuarticCover20261129.quartic_chart_transition
#print axioms Manuscript15.GlobalQuarticCover20261129.generic_fibre_polynomial
