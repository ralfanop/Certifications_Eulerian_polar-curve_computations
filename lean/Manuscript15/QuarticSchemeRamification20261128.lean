import Manuscript15.ProjectiveQuarticDescent20261128
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! M15 Proposition 12.2, equations (610)-(613).
Actual affine scheme maps (not only maps of complex points), the
degree-two homogeneous coordinate-ring map, the prime-basepoint
criterion, chart reversal, and algebraic ramification prerequisites.
The projective gluing/Veronese identification and a geometric
Riemann-Hurwitz theorem are not assumed proved by this file. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Manuscript15.QuarticSchemeRamification20261128
open Manuscript15.ProjectiveQuarticDescent20261128

section Cone
variable {R : Type*} [CommRing R]

theorem homogeneous_map_equations_ring (s a b c d : R)
    (hs : s^2=2) (hbc : b^2=a*c) (hd : d^2=a^2+c^2) :
    (s*b*(a-c))^2=(a-c)^2*(2*b^2) ∧
    ((a+c)*d)^2=((a-c)^2)^2+3*(a-c)^2*(2*b^2)+2*(2*b^2)^2 := by
  constructor
  · calc
      _ = s^2*b^2*(a-c)^2 := by ring
      _ = _ := by rw [hs]; ring
  · calc
      _ = (a+c)^2*d^2 := by ring
      _ = _ := by rw [hd,hbc]; ring

theorem no_basepoint_over_domain {K : Type*} [CommRing K] [IsDomain K]
    (a b c d : K) (h2 : (2:K) ≠ 0)
    (hbc : b^2=a*c) (hd : d^2=a^2+c^2)
    (hA : (a-c)^2=0) (hC : 2*b^2=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have hz (x : K) (h : x^2=0) : x=0 := by
    by_contra hn
    exact (pow_ne_zero 2 hn) h
  have hac : a=c := sub_eq_zero.mp (hz _ hA)
  have hb2 : b^2=0 := (mul_eq_zero.mp hC).resolve_left h2
  have hb : b=0 := hz _ hb2
  have hc2 : c^2=0 := by rw [hb,hac] at hbc; simpa [pow_two] using hbc.symm
  have hc : c=0 := hz _ hc2
  have ha : a=0 := hac.trans hc
  have hd2 : d^2=0 := by simpa [ha,hc] using hd
  exact ⟨ha,hb,hc,hz _ hd2⟩

end Cone

abbrev CP := MvPolynomial (Fin 4) ℂ
def coneR1 : CP := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2
def coneR2 (p q : ℂ) : CP :=
  MvPolynomial.X 3 ^ 2 -
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.C p * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C q * MvPolynomial.X 2 ^ 2)

def coneIdeal (p q : ℂ) : Ideal CP := Ideal.span {coneR1,coneR2 p q}
abbrev ConeRing (p q : ℂ) := CP ⧸ coneIdeal p q

def cx (p q : ℂ) (i : Fin 4) : ConeRing p q :=
  Ideal.Quotient.mk (coneIdeal p q) (MvPolynomial.X i)

def cc (p q z : ℂ) : ConeRing p q :=
  Ideal.Quotient.mk (coneIdeal p q) (MvPolynomial.C z)

theorem cone_ring_relations (p q : ℂ) :
    cx p q 1 ^ 2 = cx p q 0 * cx p q 2 ∧
    cx p q 3 ^ 2 = cx p q 0 ^ 2 + cc p q p * cx p q 0 * cx p q 2 +
      cc p q q * cx p q 2 ^ 2 := by
  have h1 : coneR1 ∈ coneIdeal p q := Ideal.subset_span (by simp)
  have h2 : coneR2 p q ∈ coneIdeal p q := Ideal.subset_span (by simp)
  have hz1 := (Ideal.Quotient.eq_zero_iff_mem (I := coneIdeal p q)).2 h1
  have hz2 := (Ideal.Quotient.eq_zero_iff_mem (I := coneIdeal p q)).2 h2
  simp only [coneR1,coneR2,map_sub,map_pow,map_mul,map_add,← cx,← cc,sub_eq_zero] at hz1 hz2
  exact ⟨hz1,hz2⟩

def coneImage : Fin 4 → ConeRing 0 1 :=
  ![(cx 0 1 0-cx 0 1 2)^2, cc 0 1 (↑(Real.sqrt (2:ℝ)) : ℂ)*cx 0 1 1*(cx 0 1 0-cx 0 1 2),
    2*cx 0 1 1^2,(cx 0 1 0+cx 0 1 2)*cx 0 1 3]

def coneEval : CP →+* ConeRing 0 1 :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk (coneIdeal 0 1)).comp MvPolynomial.C) coneImage

theorem cone_eval_relations : coneEval coneR1=0 ∧ coneEval (coneR2 3 2)=0 := by
  have h := cone_ring_relations 0 1
  have hcc0 : cc 0 1 0=0 := by simp [cc]
  have hcc1 : cc 0 1 1=1 := by simp [cc]
  have hd : cx 0 1 3^2=cx 0 1 0^2+cx 0 1 2^2 := by
    simpa [hcc0,hcc1] using h.2
  have hsR : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsC : (↑(Real.sqrt (2:ℝ)) : ℂ)^2=2 := by exact_mod_cast hsR
  have hs : cc 0 1 (↑(Real.sqrt (2:ℝ)) : ℂ)^2=2 := by
    change (((Ideal.Quotient.mk (coneIdeal 0 1)).comp MvPolynomial.C)
      (↑(Real.sqrt (2:ℝ)) : ℂ))^2=2
    rw [← map_pow,hsC,map_ofNat]
  have hmap := homogeneous_map_equations_ring _ _ _ _ _ hs h.1 hd
  constructor
  · simp [coneEval,coneR1,coneImage,sub_eq_zero]
    exact hmap.1
  · simp [coneEval,coneR2,coneImage,sub_eq_zero]
    exact hmap.2

def conePullback : ConeRing 3 2 →+* ConeRing 0 1 :=
  Ideal.Quotient.lift (coneIdeal 3 2) coneEval (by
    have hle : coneIdeal 3 2 ≤ RingHom.ker coneEval := by
      apply Ideal.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact cone_eval_relations.1
      · exact cone_eval_relations.2
    intro a ha
    exact hle ha)

theorem conePullback_coordinates (i : Fin 4) :
    conePullback (cx 3 2 i) = coneImage i := by
  simp [conePullback,cx,coneEval]

/-- A genuine morphism between affine cone schemes. The projective
quotient must still be constructed at the scheme level. -/
def coneSchemeMap :
    Spec (CommRingCat.of (ConeRing 0 1)) ⟶ Spec (CommRingCat.of (ConeRing 3 2)) :=
  Spec.map (CommRingCat.ofHom conePullback)

section Chart
variable {R : Type*} [CommRing R]

theorem manuscript_chart_identity_ring (s t y j : R)
    (hs : s^2=2) (hy : y^2=1+t^4) (hj : (1-t^2)*j=1) :
    ((1+t^2)*y*j^2)^2=1+3*(s*t*j)^2+2*(s*t*j)^4 := by
  have hj2 : (1-t^2)^2*j^2=1 := by
    rw [← mul_pow,hj,one_pow]
  have hA : 1+(s*t*j)^2=(1+t^4)*j^2 := by
    calc
      _ = (1-t^2)^2*j^2+s^2*t^2*j^2 := by rw [hj2]; ring
      _ = _ := by rw [hs]; ring
  have hB : 1+2*(s*t*j)^2=(1+t^2)^2*j^2 := by
    calc
      _ = (1-t^2)^2*j^2+2*s^2*t^2*j^2 := by rw [hj2]; ring
      _ = _ := by rw [hs]; ring
  calc
    _ = ((1+t^4)*j^2)*((1+t^2)^2*j^2) := by
      calc
        _ = (1+t^2)^2*y^2*j^4 := by ring
        _ = _ := by rw [hy]; ring
    _ = (1+(s*t*j)^2)*(1+2*(s*t*j)^2) := by rw [hA,hB]
    _ = _ := by ring

end Chart

abbrev SP := MvPolynomial (Fin 3) ℂ
abbrev TP := MvPolynomial (Fin 2) ℂ
def sr1 : SP := MvPolynomial.X 1^2-(1+MvPolynomial.X 0^4)
def sr2 : SP := (1-MvPolynomial.X 0^2)*MvPolynomial.X 2-1
def tr1 : TP := MvPolynomial.X 1^2-(1+3*MvPolynomial.X 0^2+2*MvPolynomial.X 0^4)
def si : Ideal SP := Ideal.span {sr1,sr2}
def ti : Ideal TP := Ideal.span {tr1}
abbrev SourceChart := SP ⧸ si
abbrev TargetChart := TP ⧸ ti
def sx (i : Fin 3) : SourceChart := Ideal.Quotient.mk si (MvPolynomial.X i)
def sc : ℂ →+* SourceChart := (Ideal.Quotient.mk si).comp MvPolynomial.C
def chartZ : SourceChart := sc (↑(Real.sqrt (2:ℝ)) : ℂ)*sx 0*sx 2
def chartW : SourceChart := (1+sx 0^2)*sx 1*sx 2^2

theorem source_chart_relations : sx 1^2=1+sx 0^4 ∧ (1-sx 0^2)*sx 2=1 := by
  have h1 : sr1 ∈ si := Ideal.subset_span (by simp)
  have h2 : sr2 ∈ si := Ideal.subset_span (by simp)
  have hz1 := (Ideal.Quotient.eq_zero_iff_mem (I := si)).2 h1
  have hz2 := (Ideal.Quotient.eq_zero_iff_mem (I := si)).2 h2
  simp only [sr1,sr2,map_sub,map_add,map_mul,map_pow,map_one,← sx,sub_eq_zero] at hz1 hz2
  exact ⟨hz1,hz2⟩

theorem chart_relation : chartW^2=1+3*chartZ^2+2*chartZ^4 := by
  have hsR : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsC : (↑(Real.sqrt (2:ℝ)) : ℂ)^2=2 := by exact_mod_cast hsR
  have hs : sc (↑(Real.sqrt (2:ℝ)) : ℂ)^2=2 := by rw [← map_pow,hsC,map_ofNat]
  exact manuscript_chart_identity_ring _ _ _ _ hs source_chart_relations.1 source_chart_relations.2

def chartEval : TP →+* SourceChart := MvPolynomial.eval₂Hom sc ![chartZ,chartW]

theorem chart_eval_relation : chartEval tr1=0 := by
  simp [chartEval,tr1,sub_eq_zero]
  exact chart_relation

def chartPullback : TargetChart →+* SourceChart :=
  Ideal.Quotient.lift ti chartEval (by
    have hle : ti ≤ RingHom.ker chartEval := by
      apply Ideal.span_le.mpr
      intro x hx
      have he : x=tr1 := by simpa using hx
      subst x
      exact chart_eval_relation
    intro a ha
    exact hle ha)

def affineSchemeMap : Spec (CommRingCat.of SourceChart) ⟶ Spec (CommRingCat.of TargetChart) :=
  Spec.map (CommRingCat.ofHom chartPullback)

theorem chartPullback_z :
    chartPullback (Ideal.Quotient.mk ti (MvPolynomial.X 0)) = chartZ := by
  simp [chartPullback,chartEval]

theorem chartPullback_w :
    chartPullback (Ideal.Quotient.mk ti (MvPolynomial.X 1)) = chartW := by
  simp [chartPullback,chartEval]

theorem manuscript_coordinates_match (t y : ℂ) (h : y^2=t^4+1)
    (ht : 1-t^2 ≠ 0) :
    let x := mapCone (affinePoint 0 1 t y (by simpa using h))
    -x.b/x.a = (↑(Real.sqrt (2:ℝ)) : ℂ)*t/(1-t^2) ∧
    x.d/x.a = (1+t^2)*y/(1-t^2)^2 := by
  dsimp [mapCone,affinePoint]
  have hne : t^2-1 ≠ 0 := by
    intro he
    apply ht
    linear_combination -he
  constructor <;> field_simp [ht,hne] <;> ring

end Manuscript15.QuarticSchemeRamification20261128

#print axioms Manuscript15.QuarticSchemeRamification20261128.homogeneous_map_equations_ring
#print axioms Manuscript15.QuarticSchemeRamification20261128.no_basepoint_over_domain
#print axioms Manuscript15.QuarticSchemeRamification20261128.cone_ring_relations
#print axioms Manuscript15.QuarticSchemeRamification20261128.cone_eval_relations
#print axioms Manuscript15.QuarticSchemeRamification20261128.conePullback
#print axioms Manuscript15.QuarticSchemeRamification20261128.conePullback_coordinates
#print axioms Manuscript15.QuarticSchemeRamification20261128.coneSchemeMap
#print axioms Manuscript15.QuarticSchemeRamification20261128.manuscript_chart_identity_ring
#print axioms Manuscript15.QuarticSchemeRamification20261128.source_chart_relations
#print axioms Manuscript15.QuarticSchemeRamification20261128.chart_relation
#print axioms Manuscript15.QuarticSchemeRamification20261128.chart_eval_relation
#print axioms Manuscript15.QuarticSchemeRamification20261128.chartPullback
#print axioms Manuscript15.QuarticSchemeRamification20261128.affineSchemeMap
#print axioms Manuscript15.QuarticSchemeRamification20261128.chartPullback_z
#print axioms Manuscript15.QuarticSchemeRamification20261128.chartPullback_w
#print axioms Manuscript15.QuarticSchemeRamification20261128.manuscript_coordinates_match
