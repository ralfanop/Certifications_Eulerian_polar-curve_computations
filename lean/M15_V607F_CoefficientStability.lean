import M15_V607F_CatalanBounds

/-! Stability of the nonlinear coefficients with respect to the source.
The bounds do not differentiate an estimated error term. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

def catalanLipschitz (A B : ℝ) (j : ℕ) : ℝ :=
  (j+1:ℝ)*(catalan j:ℝ)*A^j*B^j

theorem catalanLipschitz_nonneg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (j : ℕ) :
    0 ≤ catalanLipschitz A B j := by unfold catalanLipschitz; positivity

theorem catalanLipschitz_zero (A B : ℝ) : catalanLipschitz A B 0 = 1 := by simp [catalanLipschitz]

theorem catalanLipschitz_succ (A B : ℝ) (j : ℕ) :
    A*(∑ ij ∈ Finset.antidiagonal j,
      (catalanLipschitz A B ij.1*catalanBound A B ij.2+
      catalanBound A B ij.1*catalanLipschitz A B ij.2)) = catalanLipschitz A B (j+1) := by
  unfold catalanLipschitz catalanBound
  rw [catalan_succ',Nat.cast_sum]
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have h := Finset.mem_antidiagonal.mp hij
  have hr : (ij.1:ℝ)+(ij.2:ℝ)=(j:ℝ) := by exact_mod_cast h
  rw [← h,pow_succ A (ij.1+ij.2),pow_add A ij.1 ij.2,
    pow_succ B (ij.1+ij.2),pow_add B ij.1 ij.2,pow_succ B ij.1,pow_succ B ij.2]
  push_cast
  ring

theorem product_difference_bound {a b c d : ℂ} {A B L M : ℝ}
    (ha : ‖a‖ ≤ A) (hd : ‖d‖ ≤ B) (hac : ‖a-c‖ ≤ L) (hbd : ‖b-d‖ ≤ M)
    (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ‖a*b-c*d‖ ≤ A*M+L*B := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  exact add_le_add (mul_le_mul ha hbd (norm_nonneg _) hA)
    (mul_le_mul hac hd (norm_nonneg _) hL)

variable (μ : Measure ℝ) [SFinite μ]
variable (K : ℝ → ℝ → ℂ) (w b b' : ℝ → ℂ)
variable (s : Set ℝ)
variable (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2)) (hk : ∀ t u, ‖K t u‖ ≤ 1)
variable (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u ∈ s)
include hK hk hw hwi hs

/-- Each stabilized radial coefficient has an explicit Lipschitz bound
for perturbations of the source in sup norm, on the same ray and kernel. -/
theorem radialCoefficient_lipschitz (hb : StronglyMeasurable b) (hb' : StronglyMeasurable b')
    {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hm : (∫ u, ‖w u‖ ∂μ) ≤ A) (hbase : ∀ u ∈ s, ‖b u‖ ≤ B)
    (hbase' : ∀ u ∈ s, ‖b' u‖ ≤ B) (hclose : ∀ u ∈ s, ‖b u-b' u‖ ≤ ε)
    (j : ℕ) : ∀ t ∈ s, ‖radialCoefficient μ K w b j t-radialCoefficient μ K w b' j t‖ ≤
      catalanLipschitz A B j*ε := by
  let a := radialCoefficient μ K w b
  let a' := radialCoefficient μ K w b'
  have ha := radialCoefficient_admissible μ K w b s hK hk hw hwi hs ⟨hb,B,hB,hbase⟩
  have ha' := radialCoefficient_admissible μ K w b' s hK hk hw hwi hs ⟨hb',B,hB,hbase'⟩
  have hbound := radialCoefficient_catalan_bound μ K w b s hK hk hw hwi hs hb hA hB hm hbase
  have hbound' := radialCoefficient_catalan_bound μ K w b' s hK hk hw hwi hs hb' hA hB hm hbase'
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => intro t ht; rw [radialCoefficient_zero,radialCoefficient_zero,catalanLipschitz_zero,one_mul]; exact hclose t ht
    | succ j =>
      intro t ht
      let f := fun u => ∑ ij ∈ Finset.antidiagonal j, a ij.1 u*a ij.2 u
      let f' := fun u => ∑ ij ∈ Finset.antidiagonal j, a' ij.1 u*a' ij.2 u
      let C := ∑ ij ∈ Finset.antidiagonal j,
        (catalanLipschitz A B ij.1*catalanBound A B ij.2+
          catalanBound A B ij.1*catalanLipschitz A B ij.2)
      have hC : 0 ≤ C := Finset.sum_nonneg fun ij _ => add_nonneg
        (mul_nonneg (catalanLipschitz_nonneg hA hB _) (catalanBound_nonneg hA hB _))
        (mul_nonneg (catalanBound_nonneg hA hB _) (catalanLipschitz_nonneg hA hB _))
      obtain ⟨hf,F,hF,hfb⟩ : Admissible s f :=
        admissible_sum s _ _ (fun ij _ => admissible_mul s (ha ij.1) (ha ij.2))
      obtain ⟨hf',F',hF',hfb'⟩ : Admissible s f' :=
        admissible_sum s _ _ (fun ij _ => admissible_mul s (ha' ij.1) (ha' ij.2))
      have hdf (u : ℝ) (hu : u ∈ s) : ‖f u-f' u‖ ≤ C*ε := by
        unfold f f' C
        rw [← Finset.sum_sub_distrib,Finset.sum_mul]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro ij hij
        have hij' := Finset.mem_antidiagonal.mp hij
        have h := product_difference_bound (hbound ij.1 u hu) (hbound' ij.2 u hu)
          (ih ij.1 (by omega) u hu) (ih ij.2 (by omega) u hu)
          (catalanBound_nonneg hA hB _) (mul_nonneg (catalanLipschitz_nonneg hA hB _) hε)
        exact h.trans_eq (by ring)
      rw [radialCoefficient_succ,radialCoefficient_succ]
      change ‖applyKernel μ K w f t-applyKernel μ K w f' t‖ ≤ _
      rw [applyKernel_sub μ K w f f' hK hk hwi hf hf' hF hF' (hs.mono hfb) (hs.mono hfb') t]
      refine (applyKernel_bound μ K w _ hK hk hwi (hf.sub hf') (mul_nonneg hC hε) (hs.mono hdf) t).trans
        ((mul_le_mul_of_nonneg_left hm (mul_nonneg hC hε)).trans_eq ?_)
      calc
        _ = (A*C)*ε := by ring
        _ = _ := by rw [show A*C=catalanLipschitz A B (j+1) from catalanLipschitz_succ A B j]

end M15.VolterraCoefficients
