import UniformLanczos.ActualLocalizedRemainder20261205

noncomputable section
open Complex Finset Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ActualFiniteJetDefect20261205

/-- Uniform bounds for every literal resolvent jet of degree at most N.
The polynomial weight is indexed by the degree, not by a spatial cutoff. -/
theorem actual_jet_growth {ι : Type*} (b : ι → Profiles) (α : ι → ℝ)
    (z : ι → ℂ) (j : ℤ) (A c B : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B)
    (hK : ∀ s i m, ‖frozenKernel (b s 0 (α s)) (z s) i m‖ ≤ A*Real.exp (-c*d i m))
    (hBond : ∀ s q m, q ≤ N → |bondJet (b s) (α s) q m| ≤ B*W m^q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ q ≤ N, ∀ s i,
      ‖resolventJet (b s) (α s) (z s) q i j‖ ≤ D*W i^q := by
  induction N with
  | zero =>
    refine ⟨A,hA,?_⟩
    intro q hq s i
    have he : q=0 := by omega
    subst q
    rw [resolvent_zero,pow_zero,mul_one]
    have hexp : Real.exp (-c*d i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (d_nonneg i j)])
    exact (hK s i j).trans (by simpa using mul_le_mul_of_nonneg_left hexp hA)
  | succ N ih =>
    obtain ⟨D,hD,hprev⟩ := ih (fun s q m hq => hBond s q m (by omega))
    let Q : ℝ := rowFactor A c 0 (N+1)*B*D
    have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (rowFactor_nonneg hA hc _ _) hB) hD
    let D' : ℝ := D+((N+1:ℕ):ℝ)*Q
    have hD' : 0 ≤ D' := by dsimp [D']; positivity
    refine ⟨D',hD',?_⟩
    intro q hq s i
    by_cases hlow : q ≤ N
    · exact (hprev q hlow s i).trans (mul_le_mul_of_nonneg_right
        (by dsimp [D']; have h := mul_nonneg (show (0:ℝ) ≤ ((N+1:ℕ):ℝ) by positivity) hQ; linarith : D ≤ D') (pow_nonneg (by linarith [W_ge_one i]) _))
    · have he : q=N+1 := by omega
      subst q
      rw [resolventJet]
      have hterm (k : Fin (N+1)) :
          ‖resolventStep (b s) (α s) (z s) (k.val+1)
            (resolventJet (b s) (α s) (z s) (N-k.val)) i j‖ ≤ Q*W i^(N+1) := by
        have hk := k.isLt
        have h := weighted_action_bound
          (frozenKernel (b s 0 (α s)) (z s))
          (bondJet (b s) (α s) (k.val+1))
          (fun m => resolventJet (b s) (α s) (z s) (N-k.val) m j)
          A c B D (N-k.val) (k.val+1) hA hc hB hD (hK s)
          (fun m => hBond s (k.val+1) m (by omega))
          (fun m => hprev (N-k.val) (by omega) s m) i
        have hadd : N-k.val+(k.val+1)=N+1 := by omega
        change ‖resolventStep (b s) (α s) (z s) (k.val+1)
          (resolventJet (b s) (α s) (z s) (N-k.val)) i j‖ ≤ _ at h
        simpa only [rowFactor, Q, hadd, zero_add] using h
      calc
        _ ≤ ∑ k : Fin (N+1), ‖resolventStep (b s) (α s) (z s) (k.val+1)
            (resolventJet (b s) (α s) (z s) (N-k.val)) i j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (N+1), Q*W i^(N+1) :=
          Finset.sum_le_sum (fun k hk => hterm k)
        _ = ((N+1:ℕ):ℝ)*Q*W i^(N+1) := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D']; linarith)
          (pow_nonneg (by linarith [W_ge_one i]) _)

/-- The finite Taylor column used in the resolvent error. -/
def finiteColumn (b : Profiles) (α : ℝ) (z : ℂ) (h : ℝ)
    (N : ℕ) (j i : ℤ) : ℂ :=
  ∑ q ∈ range N, (h:ℂ)^q*resolventJet b α z q i j

theorem finite_column_growth (b : Profiles) (α : ℝ) (z : ℂ)
    (h D : ℝ) (N : ℕ) (i j : ℤ) (hh : h ∈ Icc (0:ℝ) 1) (hD : 0 ≤ D)
    (hjet : ∀ q < N, ‖resolventJet b α z q i j‖ ≤ D*W i^q) :
    ‖finiteColumn b α z h N j i‖ ≤ (N:ℝ)*D*W i^N := by
  unfold finiteColumn
  calc
    _ ≤ ∑ q ∈ range N, ‖(h:ℂ)^q*resolventJet b α z q i j‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ range N, D*W i^N := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := mem_range.mp hq
      have hp : h^q ≤ 1 := by
        simpa using pow_le_pow_left₀ hh.1 hh.2 q
      have hw : W i^q ≤ W i^N := pow_le_pow_right₀ (W_ge_one i) hq'.le
      rw [norm_mul,norm_pow]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
      calc
        _ ≤ 1*(D*W i^q) := mul_le_mul hp (hjet q hq') (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hw hD
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul] <;> ring

/-- The defect consists of the Taylor remainder inserted into the
finite column, and exactly the discarded products of total degree >= N. -/
def defectTail (K : Kernel) (r : ℤ → ℝ) (L : ℕ → ℤ → ℝ)
    (H : ℕ → ℤ → ℂ) (P : ℤ → ℂ) (h : ℝ) (N : ℕ) (i : ℤ) : ℂ :=
  localAction K r P i +
    ∑ k ∈ range N, ∑ q ∈ range N,
      if 0 < k ∧ N ≤ k+q then (h:ℂ)^(k+q)*localAction K (L k) (H q) i else 0

/-- Quantitative defect bound, including the high-degree finite products.
The remainder of the bonds is an input from the ordinary Taylor theorem. -/
theorem actual_defect_tail_bound (K : Kernel) (r : ℤ → ℝ)
    (L : ℕ → ℤ → ℝ) (H : ℕ → ℤ → ℂ) (P : ℤ → ℂ)
    (h A c B D E : ℝ) (N : ℕ) (i : ℤ)
    (hh : h ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hc : 0 < c)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hK : ∀ i m, ‖K i m‖ ≤ A*Real.exp (-c*d i m))
    (hr : ∀ m, |r m| ≤ (B*h^N)*W m^N)
    (hL : ∀ k < N, ∀ m, |L k m| ≤ B*W m^N)
    (hH : ∀ q < N, ∀ m, ‖H q m‖ ≤ D*W m^N)
    (hP : ∀ m, ‖P m‖ ≤ E*W m^N) :
    ‖defectTail K r L H P h N i‖ ≤
      (rowFactor A c N N*B*(E+(N:ℝ)^2*D))*h^N*W i^(2*N) := by
  let Q := rowFactor A c N N
  have hQ : 0 ≤ Q := rowFactor_nonneg hA hc _ _
  have hw : 0 ≤ W i^(N+N) := by
    exact pow_nonneg (by linarith [W_ge_one i]) _
  have hfirst := weighted_action_bound K r P A c (B*h^N) E N N
    hA hc (mul_nonneg hB (pow_nonneg hh.1 _)) hE hK hr hP i
  have hterm : ∀ k < N, ∀ q < N,
      ‖if 0 < k ∧ N ≤ k+q then (h:ℂ)^(k+q)*localAction K (L k) (H q) i else 0‖
        ≤ h^N*Q*B*D*W i^(N+N) := by
    intro k hk q hq
    by_cases he : 0 < k ∧ N ≤ k+q
    · rw [if_pos he,norm_mul,norm_pow]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
      have hb := weighted_action_bound K (L k) (H q) A c B D N N
        hA hc hB hD hK (hL k hk) (hH q hq) i
      calc
        _ ≤ h^N*(Q*B*D*W i^(N+N)) :=
          mul_le_mul (pow_le_pow_of_le_one hh.1 hh.2 he.2) hb (norm_nonneg _) (pow_nonneg hh.1 _)
        _ = _ := by ring
    · rw [if_neg he,norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hh.1 _) hQ) hB) hD) hw
  have hsum : ‖∑ k ∈ range N, ∑ q ∈ range N,
      if 0 < k ∧ N ≤ k+q then (h:ℂ)^(k+q)*localAction K (L k) (H q) i else 0‖ ≤
      (N:ℝ)^2*(h^N*Q*B*D*W i^(N+N)) := by
    calc
      _ ≤ ∑ k ∈ range N, ‖∑ q ∈ range N,
          if 0 < k ∧ N ≤ k+q then (h:ℂ)^(k+q)*localAction K (L k) (H q) i else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ range N, ∑ q ∈ range N,
          ‖if 0 < k ∧ N ≤ k+q then (h:ℂ)^(k+q)*localAction K (L k) (H q) i else 0‖ :=
        Finset.sum_le_sum (fun k hk => norm_sum_le _ _)
      _ ≤ ∑ _k ∈ range N, ∑ _q ∈ range N, h^N*Q*B*D*W i^(N+N) := by
        exact Finset.sum_le_sum (fun k hk => Finset.sum_le_sum
          (fun q hq => hterm k (mem_range.mp hk) q (mem_range.mp hq)))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul] <;> ring
  unfold defectTail
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ Q*(B*h^N)*E*W i^(N+N)+(N:ℝ)^2*(h^N*Q*B*D*W i^(N+N)) :=
      add_le_add hfirst hsum
    _ = _ := by rw [show 2*N=N+N by omega]; dsimp [Q]; ring

end UniformLanczos.ActualFiniteJetDefect20261205
#print axioms UniformLanczos.ActualFiniteJetDefect20261205.actual_jet_growth
#print axioms UniformLanczos.ActualFiniteJetDefect20261205.finite_column_growth
#print axioms UniformLanczos.ActualFiniteJetDefect20261205.actual_defect_tail_bound
