import Manuscript15.ProjectiveQuarticCharts20261127

/-! Actual complex projective point quotient of the two quartic
complete intersections, and simplicity of their finite branch roots.
This is not yet a morphism of schemes or a proof of genus via
Riemann-Hurwitz. -/

noncomputable section
namespace Manuscript15.QuarticProjectiveDescent20261201
open Manuscript15.ProjectiveQuarticCharts20261127

structure H where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def scale (s : ℂ) (p : H) : H := ⟨s*p.a,s*p.b,s*p.c,s*p.d⟩
def nz (p : H) : Prop := ¬ (p.a=0 ∧ p.b=0 ∧ p.c=0 ∧ p.d=0)
def Rep (r q : ℂ) :=
  {p : H // nz p ∧ p.b^2=p.a*p.c ∧ p.d^2=p.a^2+r*p.a*p.c+q*p.c^2}

theorem scale_one (p : H) : scale 1 p = p := by
  cases p
  simp [scale]

theorem scale_mul (s t : ℂ) (p : H) :
    scale s (scale t p) = scale (s*t) p := by
  cases p
  simp only [scale]
  congr 1 <;> ring

def projSetoid (r q : ℂ) : Setoid (Rep r q) where
  r p z := ∃ s : ℂ, s ≠ 0 ∧ z.val = scale s p.val
  iseqv := by
    constructor
    · intro p
      exact ⟨1,one_ne_zero,(scale_one p.val).symm⟩
    · intro p z h
      obtain ⟨s,hs,he⟩ := h
      refine ⟨1/s,div_ne_zero one_ne_zero hs,?_⟩
      rw [he,scale_mul,show (1/s)*s=1 by field_simp,scale_one]
    · intro p z w h1 h2
      obtain ⟨s,hs,he⟩ := h1
      obtain ⟨t,ht,hf⟩ := h2
      exact ⟨t*s,mul_ne_zero ht hs,by rw [hf,he,scale_mul]⟩

def forward (p : H) : H :=
  ⟨(p.a-p.c)^2,(↑(Real.sqrt (2:ℝ)):ℂ)*p.b*(p.a-p.c),
    2*p.b^2,(p.a+p.c)*p.d⟩

def forwardRep (p : Rep 0 1) : Rep 3 2 := by
  have hd : p.val.d^2=p.val.a^2+p.val.c^2 := by simpa using p.property.2.2
  have hn := no_homogeneous_basepoint p.val.a p.val.b p.val.c p.val.d
    p.property.2.1 hd p.property.1
  have he := homogeneous_map_equations p.val.a p.val.b p.val.c p.val.d p.property.2.1 hd
  refine ⟨forward p.val,?_⟩
  refine ⟨hn,?_,?_⟩
  · dsimp [forward]
    calc
      _ = (↑(Real.sqrt (2:ℝ)):ℂ)^2*p.val.b^2*(p.val.a-p.val.c)^2 := by ring
      _ = _ := he.1
  · exact he.2

theorem forward_scale (s : ℂ) (p : H) :
    forward (scale s p) = scale (s^2) (forward p) := by
  cases p
  simp only [forward,scale]
  congr 1 <;> ring

def Source := Quotient (projSetoid 0 1)
def Target := Quotient (projSetoid 3 2)

def projectiveForward : Source → Target :=
  Quotient.lift (fun p => Quotient.mk (projSetoid 3 2) (forwardRep p)) (by
    intro p z h
    obtain ⟨s,hs,he⟩ := h
    apply Quotient.sound
    exact ⟨s^2,pow_ne_zero 2 hs,by
      change forward z.val = scale (s^2) (forward p.val)
      rw [he,forward_scale]⟩)

theorem source_branch_simple (t : ℂ) (h : t^4+1=0) : 4*t^3 ≠ 0 := by
  intro hz
  have ht : t ≠ 0 := by
    intro ht
    rw [ht] at h
    norm_num at h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)) hz

theorem target_branch_factorization (t : ℂ) :
    1+3*t^2+2*t^4 = (1+t^2)*(1+2*t^2) := by ring

theorem target_branch_simple (t : ℂ) (h : 1+3*t^2+2*t^4=0) :
    6*t+8*t^3 ≠ 0 := by
  have ht : t ≠ 0 := by
    intro hz
    rw [hz] at h
    norm_num at h
  intro hz
  have hfac : t*(6+8*t^2)=0 := by linear_combination hz
  have he := (mul_eq_zero.mp hfac).resolve_left ht
  have hx : t^2 = -(3/4:ℂ) := by linear_combination he/8
  rw [show t^4=(t^2)^2 by ring,hx] at h
  norm_num at h

end Manuscript15.QuarticProjectiveDescent20261201

#print axioms Manuscript15.QuarticProjectiveDescent20261201.projSetoid
#print axioms Manuscript15.QuarticProjectiveDescent20261201.forwardRep
#print axioms Manuscript15.QuarticProjectiveDescent20261201.forward_scale
#print axioms Manuscript15.QuarticProjectiveDescent20261201.projectiveForward
#print axioms Manuscript15.QuarticProjectiveDescent20261201.source_branch_simple
#print axioms Manuscript15.QuarticProjectiveDescent20261201.target_branch_factorization
#print axioms Manuscript15.QuarticProjectiveDescent20261201.target_branch_simple
