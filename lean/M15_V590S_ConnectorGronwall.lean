import M15_V590S_ConnectorError
import Mathlib.Analysis.ODE.Gronwall

/-! Explicit stability estimate for the modulated two-component
connector system. All constants are independent of the small
frequency; the initial defect and inhomogeneous term are of the
same small order. -/
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Complex
namespace M15.Threshold

theorem connector_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (δ K : ℝ) (hδ : 0 ≤ δ) (hK : 1 ≤ K)
    (hc : ContinuousOn f (Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt f (f' t) (Ici t) t)
    (hstart : ‖f 0‖ ≤ δ)
    (hode : ∀ t ∈ Ico (0:ℝ) 1, ‖f' t‖ ≤ K*‖f t‖+δ) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ 2*δ*Real.exp K := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd hstart hode t ht
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  rw [gronwallBound_of_K_ne_0 hK0.ne',sub_zero] at h
  have hexp : Real.exp (K*t) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hK0.le ht.2)
  have h₁ := mul_le_mul_of_nonneg_left hexp hδ
  have h₂ : δ/K*(Real.exp (K*t)-1) ≤ δ*Real.exp K := by
    calc
      _ ≤ δ/K*Real.exp K := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self hδ hK) (Real.exp_nonneg _)
  linarith

/-- For a modulated wave error pair (S-1,T), the small coupling
bound and a bounded transport coefficient suffice for a uniform
estimate via Grönwall. -/
theorem modulated_connector_norm_bound (S T A B : ℝ → ℂ)
    (δ M : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M)
    (hS : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt S (A t*T t) t)
    (hT : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt T (2*A t*T t+B t*S t) t)
    (hA : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ M)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ‖B t‖ ≤ δ)
    (hin : ‖(S 0-1,T 0)‖ ≤ δ) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖(S t-1,T t)‖ ≤ 2*δ*Real.exp (2*M+1) := by
  let f := fun t => (S t-1,T t)
  let f' := fun t => (A t*T t,2*A t*T t+B t*S t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (f' t) t :=
    ((hS t ht).sub_const 1).prodMk (hT t ht)
  apply connector_gronwall f f' δ (2*M+1) hδ (by linarith)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) hin
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have h₁ : ‖T t‖ ≤ ‖f t‖ := le_max_right _ _
  have h₂ : ‖S t-1‖ ≤ ‖f t‖ := le_max_left _ _
  have hS' : ‖S t‖ ≤ ‖f t‖+1 := by
    calc
      _ = ‖(S t-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖S t-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  change max ‖A t*T t‖ ‖2*A t*T t+B t*S t‖ ≤ _
  apply max_le
  · rw [norm_mul]
    have h := mul_le_mul (hA t ht') h₁ (norm_nonneg _) hM
    nlinarith [norm_nonneg (f t)]
  · calc
      _ ≤ ‖2*A t*T t‖+‖B t*S t‖ := norm_add_le _ _
      _ ≤ 2*M*‖f t‖+δ*(‖f t‖+1) := by
        rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left (hA t ht') (by norm_num)) h₁ (norm_nonneg _) (by positivity))
          (mul_le_mul (hB t ht') hS' (norm_nonneg _) hδ)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hδ1 (norm_nonneg (f t))]

end M15.Threshold
