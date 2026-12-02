import Manuscript15.CreaseSixthOrderComposition20261201

/-! New edition (844) and (845): terminal uniform remainder assembly
for the actual phase integral, not just the Taylor polynomial. -/
noncomputable section
open Set
namespace Manuscript15.CreaseTerminalUniformRemainder20261201
open Manuscript15.CreaseUniformPhaseRemainder20261201
open Manuscript15.CreaseIntegratedPhase20261201
open Manuscript15.CreaseSixthOrderComposition20261201

def cubic (k u : ℝ) := k*u-k*(1+k^2)*u^3/6
def H (u : ℝ) := 1+u^2/2+u^4/24
def Q (p : ℝ) := 1-p^2/2+p^4/24
def target (k u : ℝ) := (1-k^2)*u^2/2+(1-2*k^2+5*k^4)*u^4/24
def D (k u : ℝ) := Real.cosh u*Real.cos (phase k u)-1

def tail (k u : ℝ) : ℝ :=
  let a := k*(1+k^2)/6
  (k*a+k^4/24)/2-k^2/48+(k*a+k^4/24)*u^2/24+
    H u*quarticTail k a u

theorem tail_uniform (K : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k u : ℝ, 0 ≤ k → k ≤ K → |u| ≤ 1 → |tail k u| ≤ B := by
  let S : Set (ℝ × ℝ) := Icc 0 K ×ˢ Icc (-1) 1
  let F : ℝ × ℝ → ℝ := fun x => |tail x.1 x.2|
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF : Continuous F := by
    unfold F tail H quarticTail
    fun_prop
  obtain ⟨B,hB⟩ := hS.bddAbove_image hF.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro k u hk hkK hu
  have hx : (k,u) ∈ S := ⟨⟨hk,hkK⟩,abs_le.mp hu⟩
  exact (hB (mem_image_of_mem F hx)).trans (le_max_left _ _)

theorem cubic_bound (K k u : ℝ) (hk : 0 ≤ k) (hkK : k ≤ K) (hu : |u| ≤ 1) :
    |cubic k u| ≤ (K+coeff K 1)*|u| := by
  have hK : 0 ≤ K := hk.trans hkK
  have hc : 0 ≤ coeff K 1 := by unfold coeff; positivity
  have he : |phase k u-cubic k u| ≤ coeff K 1*|u| ^5 :=
    integrated_uniform_fifth K 1 k u hk hkK hu
  have hp : |phase k u| ≤ K*|u| :=
    (phase_linear_bound k u hk).trans (mul_le_mul_of_nonneg_right hkK (abs_nonneg u))
  have hu5 : |u| ^5 ≤ |u| := by
    calc
      _ = |u| * |u| ^4 := by ring
      _ ≤ |u| * (1:ℝ)^4 := by gcongr
      _ = _ := by ring
  calc
    |cubic k u| = |phase k u-(phase k u-cubic k u)| := by congr 1 <;> ring
    _ ≤ |phase k u| + |phase k u-cubic k u| := abs_sub _ _
    _ ≤ K*|u| + coeff K 1*|u| ^5 := add_le_add hp he
    _ ≤ K*|u| + coeff K 1*|u| :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hu5 hc)
    _ = _ := by ring

theorem terminal_uniform_sixth (K : ℝ) (hK : 0 ≤ K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      ∀ k u : ℝ, 0 ≤ k → k ≤ K → |u| ≤ δ →
        |D k u-target k u| ≤ C*|u| ^6 := by
  obtain ⟨B,hB,hTail⟩ := tail_uniform K
  let c := coeff K 1
  let A := K+c
  have hc : 0 ≤ c := by dsimp [c,coeff]; positivity
  have hA : 0 ≤ A := by dsimp [A]; linarith
  let δ := min 1 (1/(A+1))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ,Real.exp 1+2*(A*c+(1/100)*A^6)+B,hδ,by positivity,?_⟩
  intro k u hk hkK hu
  have hu1 : |u| ≤ 1 := hu.trans (min_le_left _ _)
  have huδ : |u| ≤ 1/(A+1) := hu.trans (min_le_right _ _)
  have hprod : A*|u| ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < A+1)).1 huδ
    nlinarith [abs_nonneg u]
  let p := cubic k u
  have hp : |p| ≤ A*|u| := cubic_bound K k u hk hkK hu1
  have hp1 : |p| ≤ 1 := hp.trans hprod
  have hcos1 : |Real.cos (phase k u)-Real.cos p| ≤ A*c*|u| ^6 :=
    actual_phase_cos_comparison K k u hk hkK hu1
  have hcos2 : |Real.cos p-Q p| ≤ (1/100)*|p| ^6 :=
    cos_quartic_sixth p hp1
  have hp6 : |p| ^6 ≤ A^6*|u| ^6 := by
    rw [← mul_pow]
    gcongr
  have hcos : |Real.cos (phase k u)-Q p| ≤ (A*c+(1/100)*A^6)*|u| ^6 := by
    calc
      _ = |(Real.cos (phase k u)-Real.cos p)+(Real.cos p-Q p)| := by congr 1 <;> ring
      _ ≤ |Real.cos (phase k u)-Real.cos p| + |Real.cos p-Q p| := abs_add_le _ _
      _ ≤ A*c*|u| ^6+(1/100)*|p| ^6 := add_le_add hcos1 hcos2
      _ ≤ A*c*|u| ^6+(1/100)*(A^6*|u| ^6) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hp6 (by norm_num))
      _ = _ := by ring
  have hh : |Real.cosh u-H u| ≤ Real.exp 1*|u| ^6 :=
    cosh_quartic_sixth 1 u hu1
  have hH : |H u| ≤ 2 := by
    have hu2 : u^2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg u) (by norm_num : (0:ℝ) ≤ 1)).2 hu1
      simpa [sq_abs] using h
    have hu4 : u^4 ≤ 1 := by nlinarith [sq_nonneg (u^2-1)]
    unfold H
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hmul : |Real.cosh u*Real.cos (phase k u)-H u*Q p| ≤
      (Real.exp 1+2*(A*c+(1/100)*A^6))*|u| ^6 := by
    calc
      _ = |(Real.cosh u-H u)*Real.cos (phase k u)+
          H u*(Real.cos (phase k u)-Q p)| := by congr 1 <;> ring
      _ ≤ |(Real.cosh u-H u)*Real.cos (phase k u)| + 
          |H u*(Real.cos (phase k u)-Q p)| := abs_add_le _ _
      _ ≤ (Real.exp 1*|u| ^6)*1+2*((A*c+(1/100)*A^6)*|u| ^6) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hh (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
          (mul_le_mul hH hcos (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hpoly : H u*Q p-1-target k u = u^6*tail k u := by
    have h := exact_composed_polynomial_tail k u
    dsimp [H,Q,p,cubic,target,tail] at *
    linarith
  have hpoly' : |H u*Q p-1-target k u| ≤ B*|u| ^6 := by
    rw [hpoly,abs_mul,abs_pow]
    calc
      _ ≤ |u| ^6*B := mul_le_mul_of_nonneg_left (hTail k u hk hkK hu1) (by positivity)
      _ = _ := by ring
  calc
    |D k u-target k u| =
      |(Real.cosh u*Real.cos (phase k u)-H u*Q p)+(H u*Q p-1-target k u)| := by
        unfold D
        congr 1 <;> ring
    _ ≤ |Real.cosh u*Real.cos (phase k u)-H u*Q p| + |H u*Q p-1-target k u| := abs_add_le _ _
    _ ≤ _ := by
      have h := add_le_add hmul hpoly'
      convert h using 1 <;> ring

theorem self_dual_uniform_sixth :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ δ →
      |D 1 u-u^4/6| ≤ C*|u| ^6 := by
  obtain ⟨δ,C,hδ,hC,h⟩ := terminal_uniform_sixth 1 (by norm_num)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro u hu
  have hh := h 1 u (by norm_num) (by norm_num) hu
  have he : target 1 u=u^4/6 := by unfold target; ring
  simpa only [he] using hh

end Manuscript15.CreaseTerminalUniformRemainder20261201

#print axioms Manuscript15.CreaseTerminalUniformRemainder20261201.tail_uniform
#print axioms Manuscript15.CreaseTerminalUniformRemainder20261201.cubic_bound
#print axioms Manuscript15.CreaseTerminalUniformRemainder20261201.terminal_uniform_sixth
#print axioms Manuscript15.CreaseTerminalUniformRemainder20261201.self_dual_uniform_sixth
