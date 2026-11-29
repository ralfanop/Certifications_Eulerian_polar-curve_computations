import UniformLanczos.ResolventPolynomialProducts20261129

noncomputable section
open UniformLanczos.Rate514
open UniformLanczos.ResolventPolynomialProducts20261129
namespace UniformLanczos.ResolventChainLocalization20261129

def d (i j : ℤ) : ℝ := |(i:ℝ)-(j:ℝ)|

theorem d_nonneg (i j : ℤ) : 0 ≤ d i j := abs_nonneg _

theorem d_triangle (i j k : ℤ) : d i k ≤ d i j+d j k := by
  unfold d
  have h := abs_add_le ((i:ℝ)-(j:ℝ)) ((j:ℝ)-(k:ℝ))
  rw [show ((i:ℝ)-(j:ℝ))+((j:ℝ)-(k:ℝ))=(i:ℝ)-(k:ℝ) by ring] at h
  exact h

theorem shifted_envelope_summable (i : ℤ) :
    Summable (fun j : ℤ => ((1+d i j)^2)⁻¹) := by
  let g : ℤ → ℝ := fun n => ((1+1*|(n:ℝ)|)^2)⁻¹
  have hg : Summable g := summable_profile one_pos le_rfl
  have hh := (Equiv.subRight i).summable_iff.mpr hg
  change Summable (fun j : ℤ => g (j-i)) at hh
  simpa only [g,d,Int.cast_sub,one_mul,abs_sub_comm] using hh

theorem shifted_envelope_sum (i : ℤ) :
    (∑' j : ℤ, ((1+d i j)^2)⁻¹) = Z2 := by
  let g : ℤ → ℝ := fun n => ((1+1*|(n:ℝ)|)^2)⁻¹
  have he : (fun j : ℤ => ((1+d i j)^2)⁻¹) = fun j => g (j-i) := by
    funext j
    simp only [g,d,Int.cast_sub,one_mul,abs_sub_comm]
  rw [he]
  exact (Equiv.subRight i).tsum_eq g

theorem exp_split_bound (c : ℝ) (hc : 0 < c) (p : ℕ) (i j k : ℤ) :
    (1+d i j)^p*Real.exp (-c*d i j)*Real.exp (-(c/2)*d j k) ≤
      C (c/2) p * ((1+d i j)^2)⁻¹ * Real.exp (-(c/2)*d i k) := by
  have h := weighted_exp_bound (c/2) (d i j) (by positivity) (d_nonneg i j) p
  have he : Real.exp (-(c/2)*d i j)*Real.exp (-(c/2)*d j k) ≤ Real.exp (-(c/2)*d i k) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ c/2 by positivity) (sub_nonneg.mpr (d_triangle i j k))]
  have hsplit : Real.exp (-c*d i j) =
      Real.exp (-(c/2)*d i j)*Real.exp (-(c/2)*d i j) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc
    _ = ((1+d i j)^p*Real.exp (-(c/2)*d i j))*
        (Real.exp (-(c/2)*d i j)*Real.exp (-(c/2)*d j k)) := by ring
    _ ≤ _ := mul_le_mul h he (by positivity) (by
      unfold C
      positivity)

/-- Products are defined entrywise, not by a globally bounded polynomial
Taylor array. Each intermediate bilateral series is shown summable. -/
def chain (K : ℤ → ℤ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0, i, k => if i=k then 1 else 0
  | n+1, i, k => ∑' j : ℤ, K i j * chain K n j k

theorem Z2_nonneg : 0 ≤ Z2 := tsum_nonneg (fun _ => by positivity)

theorem chain_bound (K : ℤ → ℤ → ℝ) (c A : ℝ)
    (hc : 0 < c) (hA : 0 ≤ A) (p : ℕ)
    (hK0 : ∀ i j, 0 ≤ K i j)
    (hK : ∀ i j, K i j ≤ A*(1+d i j)^p*Real.exp (-c*d i j)) :
    ∀ n i k, 0 ≤ chain K n i k ∧
      chain K n i k ≤ (A*C (c/2) p*Z2)^n * Real.exp (-(c/2)*d i k) := by
  let B : ℝ := A*C (c/2) p*Z2
  have hC : 0 ≤ C (c/2) p := by unfold C; positivity
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hA hC) Z2_nonneg
  intro n
  induction n with
  | zero =>
    intro i k
    by_cases h : i=k
    · subst k; simp [chain,d]
    · simp [chain,h,Real.exp_nonneg]
  | succ n ih =>
    intro i k
    let F : ℤ → ℝ := fun j => K i j*chain K n j k
    let Q : ℝ := A*C (c/2) p*B^n*Real.exp (-(c/2)*d i k)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hF0 : ∀ j, 0 ≤ F j := fun j => mul_nonneg (hK0 i j) (ih j k).1
    have hbound : ∀ j, F j ≤ Q*((1+d i j)^2)⁻¹ := by
      intro j
      have h := mul_le_mul (hK i j) (ih j k).2 (ih j k).1 (mul_nonneg (mul_nonneg hA (pow_nonneg (by linarith [d_nonneg i j]) _)) (Real.exp_nonneg _))
      have he := mul_le_mul_of_nonneg_left (exp_split_bound c hc p i j k) (show 0 ≤ A*B^n by positivity)
      calc
        _ ≤ (A*(1+d i j)^p*Real.exp (-c*d i j))*(B^n*Real.exp (-(c/2)*d j k)) := h
        _ = (A*B^n)*((1+d i j)^p*Real.exp (-c*d i j)*Real.exp (-(c/2)*d j k)) := by ring
        _ ≤ (A*B^n)*(C (c/2) p*((1+d i j)^2)⁻¹*Real.exp (-(c/2)*d i k)) := he
        _ = _ := by dsimp [Q]; ring
    have hG : Summable (fun j : ℤ => Q*((1+d i j)^2)⁻¹) :=
      (shifted_envelope_summable i).mul_left Q
    have hF : Summable F := Summable.of_nonneg_of_le hF0 hbound hG
    change 0 ≤ ∑' j, F j ∧ (∑' j, F j) ≤ B^(n+1)*Real.exp (-(c/2)*d i k)
    refine ⟨tsum_nonneg hF0,?_⟩
    calc
      _ ≤ ∑' j, Q*((1+d i j)^2)⁻¹ := hF.tsum_le_tsum hbound hG
      _ = Q*Z2 := by rw [tsum_mul_left,shifted_envelope_sum]
      _ = _ := by dsimp [Q,B]; rw [pow_succ]; ring

end UniformLanczos.ResolventChainLocalization20261129
#print axioms UniformLanczos.ResolventChainLocalization20261129.d_triangle
#print axioms UniformLanczos.ResolventChainLocalization20261129.shifted_envelope_summable
#print axioms UniformLanczos.ResolventChainLocalization20261129.shifted_envelope_sum
#print axioms UniformLanczos.ResolventChainLocalization20261129.exp_split_bound
#print axioms UniformLanczos.ResolventChainLocalization20261129.Z2_nonneg
#print axioms UniformLanczos.ResolventChainLocalization20261129.chain_bound
