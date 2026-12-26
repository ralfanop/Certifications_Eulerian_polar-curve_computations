import M15_V590Q_FreeEllis
import M15_V590Q_OperatorTaylor

noncomputable section
set_option maxHeartbeats 250000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {B : ℝ} (g : LogGeometry (1/2) 1 B)

def freeRegularizedOp (R : ℝ) (q : ℂ) : g.CoreOp (1/2) R :=
  q • g.crossOp (1/2) R (q^2) + (-I) • g.evenOp (1/2) R (q^2) +
    (I*q^2) • g.oddOp (1/2) R (q^2)

theorem freeRegularized_analytic (R : ℝ) {q : ℂ} (hq : q^2 ∈ ball 0 R) :
    AnalyticAt ℂ (g.freeRegularizedOp R) q := by
  have hf : AnalyticAt ℂ (fun z : ℂ => z^2) q := analyticAt_id.pow 2
  have hC : AnalyticAt ℂ (fun z : ℂ => g.crossOp (1/2) R (z^2)) q :=
    (g.crossOp_analytic (1/2) R _ hq).comp (f := fun z : ℂ => z^2) (x := q) hf
  have hE : AnalyticAt ℂ (fun z : ℂ => g.evenOp (1/2) R (z^2)) q :=
    (g.evenOp_analytic (1/2) R _ hq).comp (f := fun z : ℂ => z^2) (x := q) hf
  have hO : AnalyticAt ℂ (fun z : ℂ => g.oddOp (1/2) R (z^2)) q :=
    (g.oddOp_analytic (1/2) R _ hq).comp (f := fun z : ℂ => z^2) (x := q) hf
  have hId : AnalyticAt ℂ (fun z : ℂ => z) q := analyticAt_id
  have hI : AnalyticAt ℂ (fun _ : ℂ => I) q := analyticAt_const
  have hnegI : AnalyticAt ℂ (fun _ : ℂ => -I) q := analyticAt_const
  unfold freeRegularizedOp
  exact ((hId.smul hC).add (hnegI.smul hE)).add ((hI.mul hf).smul hO)

theorem ellis_admittance (ζ : ℂ) : g.admittance (1/2) ζ=(I*Complex.exp ζ)⁻¹ := by
  rw [admittance,g.ellis_centerA,g.ellis_centerB,one_div]

theorem ellis_impedance (ζ : ℂ) : g.impedance (1/2) ζ=I*Complex.exp ζ := by
  rw [impedance,g.ellis_centerA,g.ellis_centerB,div_one]

theorem freeRegularized_eq (R : ℝ) (ζ : ℂ) :
    g.freeRegularizedOp R (Complex.exp ζ) = Complex.exp ζ • g.projectiveOp (1/2) R ζ := by
  have hq := Complex.exp_ne_zero ζ
  have h : Complex.exp ζ * (I*Complex.exp ζ)⁻¹ = -I := by
    field_simp [hq,I_ne_zero]
    rw [← mul_assoc,I_mul_I,neg_one_mul,neg_neg]
  simp only [freeRegularizedOp,projectiveOp,energy,g.ellis_admittance,g.ellis_impedance,smul_add,smul_smul,h]
  rw [show Complex.exp ζ*(I*Complex.exp ζ)=I*(Complex.exp ζ)^2 by ring]

theorem freeRegularized_zero (R : ℝ) :
    g.freeRegularizedOp R 0 = (-I) • g.evenOp (1/2) R 0 := by
  simp [freeRegularizedOp]

theorem ellis_operator_period (R : ℝ) (j : ℤ) (ζ : ℂ) :
    g.projectiveOp (1/2) R ζ = g.projectiveOp (1/2) R (deck j ζ) :=
  g.projectiveOp_deck_equal (1/2) R j (g.ellis_deckCross j ζ) (g.ellis_W_ne ζ) (g.ellis_W_ne (deck j ζ))

theorem freeRegularized_all_orders (R : ℝ) (hR : 0 < R) :
    ∃ a : ℕ → g.CoreOp (1/2) R,
      (∀ᶠ q in 𝓝 (0:ℂ), HasSum (fun j => q^j • a j) (g.freeRegularizedOp R q)) ∧
      (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ᶠ q in 𝓝 (0:ℂ), ‖g.freeRegularizedOp R q-∑ j ∈ Finset.range N,q^j • a j‖ ≤ C*‖q‖^N) := by
  exact analytic_series_remainder (g.freeRegularized_analytic R (by simpa using mem_ball_self (x:=(0:ℂ)) hR))

theorem freeLaurent_all_orders (R : ℝ) (hR : 0 < R) :
    ∃ a : ℕ → g.CoreOp (1/2) R,
      (∀ᶠ q in 𝓝 (0:ℂ), ∀ ζ : ℂ, Complex.exp ζ=q →
        HasSum (fun j => (q⁻¹*q^j) • a j) (g.projectiveOp (1/2) R ζ)) ∧
      (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ᶠ q in 𝓝 (0:ℂ), ∀ ζ : ℂ, Complex.exp ζ=q →
          ‖g.projectiveOp (1/2) R ζ-∑ j ∈ Finset.range N,(q⁻¹*q^j) • a j‖ ≤
            ‖q⁻¹‖*(C*‖q‖^N)) := by
  obtain ⟨a,ha,hb⟩ := g.freeRegularized_all_orders R hR
  refine ⟨a,?_,fun N => ?_⟩
  · filter_upwards [ha] with q hq ζ he
    have hn : q≠0 := he ▸ Complex.exp_ne_zero ζ
    have heq : g.freeRegularizedOp R q = q • g.projectiveOp (1/2) R ζ := by
      rw [← he,g.freeRegularized_eq]
    have hh := hq.const_smul q⁻¹
    rw [heq,smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
    exact hh.congr_fun (fun n => (smul_smul _ _ _).symm)
  · obtain ⟨C,hC,hb'⟩ := hb N
    refine ⟨C,hC,?_⟩
    filter_upwards [hb'] with q hq ζ he
    have hn : q≠0 := he ▸ Complex.exp_ne_zero ζ
    have heq : g.freeRegularizedOp R q = q • g.projectiveOp (1/2) R ζ := by rw [← he,g.freeRegularized_eq]
    have hz := mul_le_mul_of_nonneg_left hq (norm_nonneg q⁻¹)
    rw [← norm_smul,heq,smul_sub,smul_smul,inv_mul_cancel₀ hn,one_smul,Finset.smul_sum] at hz
    simpa only [smul_smul] using hz

end M15.Normalized.ComplexGeometry.LogGeometry
