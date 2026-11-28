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
  simp only [coneR1,coneR2,map_sub,map_pow,map_mul,map_add,sub_eq_zero] at hz1 hz2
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
  · simp [coneEval,coneR1,coneImage,sub_eq_zero] <;> exact hmap.1
  · simp [coneEval,coneR2,coneImage,sub_eq_zero] <;> exact hmap.2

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
  simp only [sr1,sr2,map_sub,map_add,map_mul,map_pow,map_one,sub_eq_zero] at hz1 hz2
  exact ⟨hz1,hz2⟩

theorem chart_relation : chartW^2=1+3*chartZ^2+2*chartZ^4 := by
  have hsR : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsC : (↑(Real.sqrt (2:ℝ)) : ℂ)^2=2 := by exact_mod_cast hsR
  have hs : sc (↑(Real.sqrt (2:ℝ)) : ℂ)^2=2 := by rw [← map_pow,hsC,map_ofNat]
  exact manuscript_chart_identity_ring _ _ _ _ hs source_chart_relations.1 source_chart_relations.2

def chartEval : TP →+* SourceChart := MvPolynomial.eval₂Hom sc ![chartZ,chartW]

theorem chart_eval_relation : chartEval tr1=0 := by
  simp [chartEval,tr1,sub_eq_zero] <;> exact chart_relation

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
    let x := mapCone (affinePoint 0 1 t y (by simpa using h));
    -x.b/x.a = (↑(Real.sqrt (2:ℝ)) : ℂ)*t/(1-t^2) ∧
    x.d/x.a = (1+t^2)*y/(1-t^2)^2 := by
  dsimp [mapCone,affinePoint]
  have hne : t^2-1 ≠ 0 := by
    intro he
    apply ht
    linear_combination -he
  constructor <;> field_simp [ht,hne] <;> ring


/-- Exact first-order factor at a branch zero; its value at the zero
is the derivative. This is the algebraic input to a local parameter proof. -/
def branchFactor (p r t : ℂ) : ℂ :=
  t^3+t^2*r+t*r^2+r^3+p*(t+r)

theorem branch_factorization (p q r t : ℂ) (hr : r^4+p*r^2+q=0) :
    t^4+p*t^2+q=(t-r)*branchFactor p r t := by
  unfold branchFactor
  linear_combination hr

theorem branch_factor_at_root_nonzero (p q r : ℂ)
    (hq : q ≠ 0) (hdisc : 4*q-p^2 ≠ 0) (hr : r^4+p*r^2+q=0) :
    branchFactor p r r ≠ 0 := by
  have he : branchFactor p r r=4*r^3+2*p*r := by unfold branchFactor; ring
  rw [he]
  exact branch_polynomial_simple p q r hq hdisc hr

theorem local_branch_equation (p q r t w : ℂ)
    (hr : r^4+p*r^2+q=0) (hw : w^2=t^4+p*t^2+q)
    (hf : branchFactor p r t ≠ 0) :
    t-r=w^2/branchFactor p r t := by
  apply (eq_div_iff hf).2
  rw [← branch_factorization p q r t hr,hw]

theorem reciprocal_branch_equation (p q t : ℂ) (ht : t ≠ 0) :
    (t⁻¹)^4+p*(t⁻¹)^2+q=0 ↔ 1+p*t^2+q*t^4=0 := by
  constructor <;> intro h
  · have he : ((t⁻¹)^4+p*(t⁻¹)^2+q)*t^4=1+p*t^2+q*t^4 := by
      field_simp [ht] <;> ring
    rw [h,zero_mul] at he
    exact he.symm
  · have he : ((t⁻¹)^4+p*(t⁻¹)^2+q)*t^4=1+p*t^2+q*t^4 := by
      field_simp [ht] <;> ring
    rw [h] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ ht)

theorem target_manuscript_roots_exact_four :
    ∃ f : Fin 4 → ℂ, Function.Injective f ∧ ∀ z : ℂ,
      1+3*z^2+2*z^4=0 ↔ ∃ j, f j=z := by
  obtain ⟨f,hfi,hf⟩ := target_exact_four_branch_roots
  have hfn : ∀ j, f j ≠ 0 := by
    intro j hj
    have hroot := (hf (f j)).2 ⟨j,rfl⟩
    rw [hj] at hroot
    norm_num at hroot
  refine ⟨fun j => (f j)⁻¹,?_,?_⟩
  · intro i j hij
    apply hfi
    simpa only [inv_inv] using congrArg (fun x : ℂ => x⁻¹) hij
  · intro z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := by
        intro h
        rw [h] at hz
        norm_num at hz
      have hr := (reciprocal_branch_equation 3 2 z hz0).2 hz
      obtain ⟨j,hj⟩ := (hf (z⁻¹)).1 hr
      refine ⟨j,?_⟩
      change (f j)⁻¹=z
      rw [hj,inv_inv]
    · rintro ⟨j,rfl⟩
      have hr := (hf (f j)).2 ⟨j,rfl⟩
      apply (reciprocal_branch_equation 3 2 ((f j)⁻¹) (inv_ne_zero (hfn j))).1
      simpa only [inv_inv] using hr

/-- At the two points above infinity, the reciprocal chart has
coordinates (0, ±1); the derivative in the second variable is nonzero. -/
theorem infinity_chart_derivative_nonzero (w : ℂ) (hw : w^2=1) : 2*w ≠ 0 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  exact mul_ne_zero (by norm_num) hw0

theorem infinity_reciprocal_chart (p q t w : ℂ)
    (ht : t ≠ 0) (hw : w^2=t^4+p*t^2+q) :
    (w/t^2)^2=1+p*(t⁻¹)^2+q*(t⁻¹)^4 := by
  rw [div_pow,hw]
  field_simp [ht] <;> ring

/-- Exact arithmetic consequence of Riemann-Hurwitz for a degree-two
cover of a genus-zero base with the four simple ramification points
and no additional contributions. The geometric equality is explicit
as a hypothesis, not an additional trusted declaration. -/
theorem genus_one_from_riemann_hurwitz (g : ℤ)
    (e : Fin 4 → ℤ) (he : ∀ i, e i=2)
    (hRH : 2*g-2=2*(-2)+(∑ i, (e i-1))) : g=1 := by
  have hs : (∑ i, (e i-1))=4 := by simp [he,Fin.sum_univ_succ]
  rw [hs] at hRH
  omega


open Filter
open scoped Topology

def quartic (p q t : ℂ) : ℂ := t^4+p*t^2+q

theorem quartic_strict_derivative (p q t : ℂ) :
    HasStrictDerivAt (quartic p q) (4*t^3+2*p*t) t := by
  unfold quartic
  have h := ((hasStrictDerivAt_pow 4 t).add
    ((hasStrictDerivAt_pow 2 t).const_mul p)).add (hasStrictDerivAt_const t q)
  convert h using 1 <;> norm_num <;> ring

/-- Local analytic input to the branch-index-two computation.
The inverse of the quartic is differentiable with nonzero derivative
at zero. In the local curve chart the equation is exactly
quartic(t)=w², not just a formal polynomial jet. -/
theorem simple_branch_local_parameter (p q r : ℂ)
    (hq : q ≠ 0) (hdisc : 4*q-p^2 ≠ 0) (hr : quartic p q r=0) :
    ∃ τ : ℂ → ℂ,
      τ 0=r ∧ HasStrictDerivAt τ (4*r^3+2*p*r)⁻¹ 0 ∧
      (4*r^3+2*p*r)⁻¹ ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0:ℂ), quartic p q (τ (w^2))=w^2) ∧
      (∀ᶠ t in 𝓝 r, τ (quartic p q t)=t) := by
  have hder := quartic_strict_derivative p q r
  have hne : 4*r^3+2*p*r ≠ 0 :=
    branch_polynomial_simple p q r hq hdisc hr
  let τ := hder.localInverse (quartic p q) (4*r^3+2*p*r) r hne
  have hL : ∀ᶠ t in 𝓝 r, τ (quartic p q t)=t :=
    hder.eventually_left_inverse hne
  have hR : ∀ᶠ w in 𝓝 (quartic p q r), quartic p q (τ w)=w :=
    hder.eventually_right_inverse hne
  have hD : HasStrictDerivAt τ (4*r^3+2*p*r)⁻¹ (quartic p q r) :=
    hder.to_localInverse hne
  have h0 : τ 0=r := by simpa only [hr] using hL.self_of_nhds
  rw [hr] at hR hD
  have ht : Tendsto (fun w : ℂ => w^2) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    have hc : Continuous (fun w : ℂ => w^2) := by fun_prop
    have hca : Tendsto (fun w : ℂ => w^2) (𝓝 (0:ℂ)) (𝓝 ((0:ℂ)^2)) := hc.continuousAt
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hca
  exact ⟨τ,h0,hD,inv_ne_zero hne,ht.eventually hR,hL⟩

/-- Nonzero second coordinate gives a local inverse for the squaring
map. Thus the projection is locally unbranched in either affine chart,
including the two points at infinity after the reciprocal change. -/
theorem unbranched_local_square (p q t w : ℂ)
    (hw : w^2=quartic p q t) (hw0 : w ≠ 0) :
    ∃ σ : ℂ → ℂ,
      σ (quartic p q t)=w ∧
      HasStrictDerivAt σ (2*w)⁻¹ (quartic p q t) ∧
      (∀ᶠ s in 𝓝 t, (σ (quartic p q s))^2=quartic p q s) ∧
      (∀ᶠ v in 𝓝 w, σ (v^2)=v) := by
  have hder : HasStrictDerivAt (fun v : ℂ => v^2) (2*w) w := by
    simpa using hasStrictDerivAt_pow 2 w
  have hne : 2*w ≠ 0 := mul_ne_zero (by norm_num) hw0
  let σ := hder.localInverse (fun v : ℂ => v^2) (2*w) w hne
  have hL : ∀ᶠ v in 𝓝 w, σ (v^2)=v := hder.eventually_left_inverse hne
  have hR : ∀ᶠ v in 𝓝 (w^2), (σ v)^2=v := hder.eventually_right_inverse hne
  have hD : HasStrictDerivAt σ (2*w)⁻¹ (w^2) := hder.to_localInverse hne
  have h0 : σ (quartic p q t)=w := by simpa only [hw] using hL.self_of_nhds
  rw [hw] at hR hD
  have ht : Tendsto (quartic p q) (𝓝 t) (𝓝 (quartic p q t)) := by
    have hc : Continuous (quartic p q) := by unfold quartic; fun_prop
    exact hc.continuousAt
  exact ⟨σ,h0,hD,ht.eventually hR,hL⟩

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
#print axioms Manuscript15.QuarticSchemeRamification20261128.branch_factorization
#print axioms Manuscript15.QuarticSchemeRamification20261128.branch_factor_at_root_nonzero
#print axioms Manuscript15.QuarticSchemeRamification20261128.local_branch_equation
#print axioms Manuscript15.QuarticSchemeRamification20261128.reciprocal_branch_equation
#print axioms Manuscript15.QuarticSchemeRamification20261128.target_manuscript_roots_exact_four
#print axioms Manuscript15.QuarticSchemeRamification20261128.infinity_chart_derivative_nonzero
#print axioms Manuscript15.QuarticSchemeRamification20261128.infinity_reciprocal_chart
#print axioms Manuscript15.QuarticSchemeRamification20261128.genus_one_from_riemann_hurwitz
#print axioms Manuscript15.QuarticSchemeRamification20261128.quartic_strict_derivative
#print axioms Manuscript15.QuarticSchemeRamification20261128.simple_branch_local_parameter
#print axioms Manuscript15.QuarticSchemeRamification20261128.unbranched_local_square
