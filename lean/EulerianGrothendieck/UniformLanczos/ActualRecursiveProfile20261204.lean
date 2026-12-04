import UniformLanczos.ActualFormalJacobiJets20261204

noncomputable section
open Finset Complex
open UniformLanczos.ActualFormalJacobiJets20261204
namespace UniformLanczos.ActualRecursiveProfile20261204

def leading (α : ℝ) : ℝ := UniformLanczos.Profile.ξ α/2

theorem leading_positive {α : ℝ} (hα : 0<α) : 0<leading α :=
  (UniformLanczos.ActualProfilePolynomial20261202.leading_profile_bounds hα).1

theorem leading_sqrt {α : ℝ} (hα : 0<α) :
    leading α=Real.sqrt (UniformLanczos.Profile.F α) := by
  unfold leading UniformLanczos.Profile.F
  have hx := (UniformLanczos.Profile.ξ_spec hα).1.1
  rw [show UniformLanczos.Profile.ξ α^2/4=(UniformLanczos.Profile.ξ α/2)^2 by ring,
    Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]

abbrev GFunctional := Profiles → ℝ → ℕ → ℝ

def stepValue (G : GFunctional) (b : Profiles) (q : ℕ) (α : ℝ) : ℝ :=
  -(b 0 α*G b α (q+1)+
    ∑ k ∈ range q,b (k+1) α*G b α (q-k))/
    (2*deriv UniformLanczos.Profile.H (2*b 0 α))

/-- Build the entire function of alpha at every step; no circular
dependence on the new coefficient or its derivatives. -/
def stage (G : GFunctional) : ℕ → Profiles
  | 0 => fun k => if k=0 then leading else fun _ => 0
  | q+1 => fun k => if k=q+1 then stepValue G (stage G q) q else stage G q k

def profile (G : GFunctional) (q : ℕ) : ℝ → ℝ := stage G q q

theorem stage_old (G : GFunctional) (q k : ℕ) (hk : k≤q) :
    stage G (q+1) k=stage G q k := by
  simp [stage,show k≠q+1 by omega]

theorem stage_zero_above (G : GFunctional) (q k : ℕ) (hk : q<k) :
    stage G q k=fun _ => 0 := by
  induction q with
  | zero => simp [stage,show k≠0 by omega]
  | succ q ih =>
    simp only [stage,if_neg (show k≠q+1 by omega)]
    exact ih (by omega)

theorem stage_agrees (G : GFunctional) (q k : ℕ) (hk : k≤q) :
    stage G q k=profile G k := by
  induction q with
  | zero =>
    have hz : k=0 := by omega
    subst k
    rfl
  | succ q ih =>
    by_cases h : k=q+1
    · subst k
      rfl
    · rw [stage_old G q k (by omega)]
      exact ih (by omega)

theorem profile_zero (G : GFunctional) : profile G 0=leading := by
  simp [profile,stage]

def withoutTop (b : Profiles) (q : ℕ) : Profiles :=
  fun k => if k=q then fun _ => 0 else b k

/-- The exact recursive formula, for any prefix-local spectral
functional, follows from the staged construction. -/
theorem recursive_formula (G : GFunctional)
    (hG : ∀ (b c : Profiles) (α : ℝ) (j : ℕ),
      (∀ k≤j,b k=c k) → G b α j=G c α j)
    (q : ℕ) (α : ℝ) :
    profile G (q+1) α=
      -(profile G 0 α*G (withoutTop (profile G) (q+1)) α (q+1)+
        ∑ k ∈ range q,profile G (k+1) α*G (profile G) α (q-k))/
        (2*deriv UniformLanczos.Profile.H (2*profile G 0 α)) := by
  have htop : G (stage G q) α (q+1)=G (withoutTop (profile G) (q+1)) α (q+1) := by
    apply hG
    intro k hk
    by_cases he : k=q+1
    · subst k
      rw [stage_zero_above G q (q+1) (by omega)]
      simp [withoutTop]
    · rw [stage_agrees G q k (by omega)]
      simp [withoutTop,he]
  have h0 := stage_agrees G q 0 (by omega)
  have hsum : (∑ k ∈ range q,stage G q (k+1) α*G (stage G q) α (q-k))=
      ∑ k ∈ range q,profile G (k+1) α*G (profile G) α (q-k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [stage_agrees G q (k+1) (by omega)]
    rw [hG (stage G q) (profile G) α (q-k) (fun l hl => stage_agrees G q l (by omega))]
  change stage G (q+1) (q+1) α=_
  have hs : stage G (q+1) (q+1) = stepValue G (stage G q) q := by
    simp [stage]
  rw [hs]
  unfold stepValue
  rw [htop,h0,hsum]

/-- The actual candidate spectral functional is the real part of the
literal contour integral (ul-high-G). The separate reality and analytic
convergence lemmas are needed to identify it with the complex entry. -/
def actualG (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) : GFunctional :=
  fun b α q => (contourG f γ b α q).re

def actualProfile (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ) : Profiles :=
  profile (actualG f γ)

theorem actual_contour_recursion (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (q : ℕ) (α : ℝ) :
    actualProfile f γ (q+1) α=
      -(actualProfile f γ 0 α*
        actualG f γ (withoutTop (actualProfile f γ) (q+1)) α (q+1)+
        ∑ k ∈ range q,actualProfile f γ (k+1) α*
          actualG f γ (actualProfile f γ) α (q-k))/
        (2*deriv UniformLanczos.Profile.H (2*actualProfile f γ 0 α)) := by
  exact recursive_formula (actualG f γ)
    (fun b c α j h => congrArg Complex.re (contour_prefix f γ b c α j h)) q α

/-- Cancellation of the positive-degree Freud coefficient, once the
literal spectral affine response is identified with 2 Phi'(2b0).
This isolates, rather than assumes proved, the remaining analytic step. -/
theorem coefficient_cancellation (G : GFunctional)
    (hG : ∀ (b c : Profiles) (α : ℝ) (j : ℕ),
      (∀ k≤j,b k=c k) → G b α j=G c α j)
    (q : ℕ) (α : ℝ)
    (hd : deriv UniformLanczos.Profile.H (2*profile G 0 α)≠0)
    (haff :
      profile G 0 α*(G (profile G) α (q+1)-
        G (withoutTop (profile G) (q+1)) α (q+1))+
        profile G (q+1) α*G (profile G) α 0 =
        (2*deriv UniformLanczos.Profile.H (2*profile G 0 α))*profile G (q+1) α) :
    profile G 0 α*G (profile G) α (q+1)+
      (∑ k ∈ range q,profile G (k+1) α*G (profile G) α (q-k))+
      profile G (q+1) α*G (profile G) α 0=0 := by
  have hr := recursive_formula G hG q α
  have hn : 2*deriv UniformLanczos.Profile.H (2*profile G 0 α)≠0 :=
    mul_ne_zero (by norm_num) hd
  have hmul := (eq_div_iff hn).mp hr
  nlinarith [haff,hmul]

theorem recursive_step_unique (A D x y : ℝ) (hD : D≠0)
    (hx : D*x+A=0) (hy : D*y+A=0) : x=y := by
  have h : D*(x-y)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hD)

end UniformLanczos.ActualRecursiveProfile20261204
#print axioms UniformLanczos.ActualRecursiveProfile20261204.leading_positive
#print axioms UniformLanczos.ActualRecursiveProfile20261204.leading_sqrt
#print axioms UniformLanczos.ActualRecursiveProfile20261204.stage_old
#print axioms UniformLanczos.ActualRecursiveProfile20261204.stage_zero_above
#print axioms UniformLanczos.ActualRecursiveProfile20261204.stage_agrees
#print axioms UniformLanczos.ActualRecursiveProfile20261204.profile_zero
#print axioms UniformLanczos.ActualRecursiveProfile20261204.recursive_formula
#print axioms UniformLanczos.ActualRecursiveProfile20261204.actual_contour_recursion
#print axioms UniformLanczos.ActualRecursiveProfile20261204.coefficient_cancellation
#print axioms UniformLanczos.ActualRecursiveProfile20261204.recursive_step_unique
