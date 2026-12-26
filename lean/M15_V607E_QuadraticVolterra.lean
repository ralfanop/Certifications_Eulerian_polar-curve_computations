import M15_V607E_VolterraResidual

/-! Quantitative iteration of a genuinely nonlinear quadratic Volterra
map. This is a separate theorem from the linear Jost equation with
nonlinear dependence on its weight. -/
noncomputable section
set_option maxHeartbeats 350000
set_option linter.unnecessarySeqFocus false
open MeasureTheory Set Filter Topology
namespace M15.VolterraRemainder

variable (μ : Measure ℝ) [SFinite μ]

def quadraticPicard (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => b
  | N+1 => fun t => b t+applyKernel μ K w (fun u => quadraticPicard K w b N u ^ 2) t

theorem quadraticPicard_meas (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hw : StronglyMeasurable w) (hb : StronglyMeasurable b) (N : ℕ) :
    StronglyMeasurable (quadraticPicard μ K w b N) := by
  induction N with
  | zero => exact hb
  | succ N ih => exact hb.add (applyKernel_meas μ K w _ hK hw (ih.pow 2))

/-- Difference of squares in a common ball, with the exact Lipschitz
factor needed to control nonlinear substitutions. -/
theorem quadratic_diff_bound {a b : ℂ} {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖a^2-b^2‖ ≤ 2*R*‖a-b‖ := by
  rw [show a^2-b^2=(a+b)*(a-b) by ring,norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)

theorem quadraticPicard_ball (K : ℝ → ℝ → ℂ) (w b : ℝ → ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : StronglyMeasurable w) (hwi : Integrable w μ)
    (hb : StronglyMeasurable b) (hs : ∀ᵐ u ∂μ, u ∈ s)
    {R A : ℝ} (hR : 0 ≤ R) (_hA : 0 ≤ A)
    (hsmall : A*R ≤ 1/2) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ t ∈ s, ‖b t‖ ≤ R/2) (N : ℕ) :
    ∀ t ∈ s, ‖quadraticPicard μ K w b N t‖ ≤ R := by
  induction N with
  | zero => intro t ht; exact (hbase t ht).trans (by linarith)
  | succ N ih =>
    intro t ht
    have hpow : ∀ᵐ u ∂μ, ‖quadraticPicard μ K w b N u ^ 2‖ ≤ R^2 := by
      filter_upwards [hs] with u hu
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ih u hu) _
    let p := quadraticPicard μ K w b N
    have hp : StronglyMeasurable (fun u => p u^2) :=
      (quadraticPicard_meas μ K w b hK hw hb N).pow 2
    have hq : ‖applyKernel μ K w (fun u => p u^2) t‖ ≤ R^2*(∫ u, ‖w u‖ ∂μ) :=
      applyKernel_bound μ K w (fun u => p u^2) hK hk hwi hp
        (E:=R^2) (sq_nonneg R) hpow t
    have hq' : ‖applyKernel μ K w (fun u => p u^2) t‖ ≤ R^2*A :=
      hq.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg R))
    change ‖b t+applyKernel μ K w (fun u => p u^2) t‖ ≤ R
    calc
      ‖b t+applyKernel μ K w (fun u => p u^2) t‖ ≤
          ‖b t‖+‖applyKernel μ K w (fun u => p u^2) t‖ :=
        norm_add_le (b t) (applyKernel μ K w (fun u => p u^2) t)
      _ ≤ R/2+R^2*A := add_le_add (hbase t ht) hq'
      _ ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hsmall hR]


/-- Actual solution error at arbitrary order for the nonlinear quadratic
equation. Each iteration gains the factor 2*R*A, while the base defect
is at most A*R². No formal expansion is assumed. -/
theorem quadraticPicard_error (K : ℝ → ℝ → ℂ) (w b f : ℝ → ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ × ℝ => K z.1 z.2))
    (hk : ∀ t u, ‖K t u‖ ≤ 1) (hw : StronglyMeasurable w) (hwi : Integrable w μ)
    (hb : StronglyMeasurable b) (hf : StronglyMeasurable f)
    (hs : ∀ᵐ u ∂μ, u ∈ s) {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hsmall : A*R ≤ 1/2) (hm : (∫ u, ‖w u‖ ∂μ) ≤ A)
    (hbase : ∀ t ∈ s, ‖b t‖ ≤ R/2) (hfb : ∀ t ∈ s, ‖f t‖ ≤ R)
    (he : ∀ t ∈ s, f t=b t+applyKernel μ K w (fun u => f u^2) t) (N : ℕ) :
    ∀ t ∈ s, ‖f t-quadraticPicard μ K w b N t‖ ≤ A*R^2*(2*R*A)^N := by
  have hpow : ∀ᵐ u ∂μ, ‖f u^2‖ ≤ R^2 := by
    filter_upwards [hs] with u hu
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfb u hu) _
  induction N with
  | zero =>
    intro t ht
    change ‖f t-b t‖ ≤ A*R^2*(2*R*A)^0
    rw [he t ht,add_sub_cancel_left,pow_zero,mul_one]
    exact (applyKernel_bound μ K w _ hK hk hwi (hf.pow 2) (by positivity) hpow t).trans
      ((mul_le_mul_of_nonneg_left hm (sq_nonneg R)).trans_eq (mul_comm _ _))
  | succ N ih =>
    intro t ht
    let p := quadraticPicard μ K w b N
    have hp := quadraticPicard_meas μ K w b hK hw hb N
    have hpb := quadraticPicard_ball μ K w b s hK hk hw hwi hb hs hR hA hsmall hm hbase N
    have hp2 : ∀ᵐ u ∂μ, ‖p u^2‖ ≤ R^2 := by
      filter_upwards [hs] with u hu
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpb u hu) _
    have hd : ∀ᵐ u ∂μ, ‖f u^2-p u^2‖ ≤ 2*R*(A*R^2*(2*R*A)^N) := by
      filter_upwards [hs] with u hu
      exact (quadratic_diff_bound (hfb u hu) (hpb u hu)).trans
        (mul_le_mul_of_nonneg_left (ih u hu) (by positivity))
    have hsub := applyKernel_sub μ K w (fun u => f u^2) (fun u => p u^2)
      hK hk hwi (hf.pow 2) (hp.pow 2) (F:=R^2) (G:=R^2)
      (by positivity) (by positivity) hpow hp2 t
    change ‖f t-(b t+applyKernel μ K w (fun u => p u^2) t)‖ ≤ _
    rw [he t ht, add_sub_add_left_eq_sub]
    change ‖applyKernel μ K w (fun u => f u^2) t-applyKernel μ K w (fun u => p u^2) t‖ ≤ _
    rw [hsub]
    calc
      _ ≤ (2*R*(A*R^2*(2*R*A)^N))*(∫ u, ‖w u‖ ∂μ) :=
        applyKernel_bound μ K w _ hK hk hwi ((hf.pow 2).sub (hp.pow 2)) (by positivity) hd t
      _ ≤ (2*R*(A*R^2*(2*R*A)^N))*A := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [pow_succ]; ring


end M15.VolterraRemainder
