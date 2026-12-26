import M15_V590Q_ProjectiveOperator

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySimpa false
open Set Complex Filter Topology Metric MeasureTheory Asymptotics
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem series_diagonal (p : FormalMultilinearSeries ℂ ℂ E) (n : ℕ) (e : ℂ) :
    p n (fun _ => e) = e^n • p n (fun _ => 1) := by
  simpa using (p n).map_smul_univ (fun _ => e) (fun _ => (1:ℂ))

theorem analytic_scalar_series {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    ∃ a : ℕ → E, ∀ᶠ e in 𝓝 (0:ℂ), HasSum (fun n => e^n • a n) (f e) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨fun n => p n (fun _ => 1),?_⟩
  filter_upwards [hp.eventually_hasSum] with e he
  rw [zero_add] at he
  exact he.congr_fun (fun n => (series_diagonal p n e).symm)

theorem analytic_series_remainder {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    ∃ a : ℕ → E, (∀ᶠ e in 𝓝 (0:ℂ), HasSum (fun n => e^n • a n) (f e)) ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ e in 𝓝 (0:ℂ),
        ‖f e-∑ n ∈ Finset.range N,e^n • a n‖ ≤ C*‖e‖^N := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨fun n => p n (fun _ => 1),?_,fun N => ?_⟩
  · filter_upwards [hp.eventually_hasSum] with e he
    rw [zero_add] at he
    exact he.congr_fun (fun n => (series_diagonal p n e).symm)
  · obtain ⟨C,hC,hb⟩ := (hp.isBigO_sub_partialSum_pow N).exists_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [hb.bound] with e he
    have hsum : p.partialSum N e = ∑ n ∈ Finset.range N,e^n • p n (fun _ => 1) := by
      unfold FormalMultilinearSeries.partialSum
      apply Finset.sum_congr rfl
      intro n hn
      exact series_diagonal p n e
    change ‖f (0+e)-p.partialSum N e‖ ≤ C*‖(‖e‖^N:ℝ)‖ at he
    rw [zero_add,hsum,Real.norm_of_nonneg (by positivity)] at he
    exact he

theorem power_series_smul_sum (a b d : ℕ → E) (u v e : ℂ) {A B D : E}
    (ha : HasSum (fun n => e^n • a n) A) (hb : HasSum (fun n => e^n • b n) B)
    (hd : HasSum (fun n => e^n • d n) D) :
    HasSum (fun n => e^n • (a n+u • b n+v • d n)) (A+u • B+v • D) := by
  have h := (ha.add (hb.const_smul u)).add (hd.const_smul v)
  convert h using 1
  funext n
  simp only [smul_add,smul_smul,mul_comm]

theorem power_series_partial_distrib (a b d : ℕ → E) (u v e : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, e^n • (a n+u • b n+v • d n)) =
      (∑ n ∈ Finset.range N,e^n • a n)+u • (∑ n ∈ Finset.range N,e^n • b n)+
        v • (∑ n ∈ Finset.range N,e^n • d n) := by
  simp only [smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,mul_comm]

theorem projective_norm_remainder (A B D a b d : E) (u v : ℂ) (C t : ℝ)
    (ha : ‖A-a‖ ≤ C*t) (hb : ‖B-b‖ ≤ C*t) (hd : ‖D-d‖ ≤ C*t) :
    ‖A+u • B+v • D-(a+u • b+v • d)‖ ≤ C*t*(1+‖u‖+‖v‖) := by
  rw [show A+u • B+v • D-(a+u • b+v • d)=(A-a)+u • (B-b)+v • (D-d) by
    simp only [smul_sub]; abel]
  calc
    _ ≤ ‖A-a‖+‖u • (B-b)‖+‖v • (D-d)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ C*t+‖u‖*(C*t)+‖v‖*(C*t) := by
      rw [norm_smul,norm_smul]
      exact add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ = _ := by ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem projectiveOp_all_orders (R : ℝ) (hR : 0 < R) :
    ∃ a b d : ℕ → g.CoreOp c R,
      (∀ᶠ e in 𝓝 (0:ℂ),
        ∀ ζ : ℂ, energy ζ=e →
          HasSum (fun j => e^j • (a j+g.admittance c ζ • b j+g.impedance c ζ • d j))
            (g.projectiveOp c R ζ)) ∧
      ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ e in 𝓝 (0:ℂ), ∀ ζ : ℂ, energy ζ=e →
        ‖g.projectiveOp c R ζ-(∑ j ∈ Finset.range N,
          e^j • (a j+g.admittance c ζ • b j+g.impedance c ζ • d j))‖ ≤
          C*‖e‖^N*(1+‖g.admittance c ζ‖+‖g.impedance c ζ‖) := by
  obtain ⟨a,ha,hra⟩ := analytic_series_remainder (g.crossOp_analytic c R 0 (mem_ball_self hR))
  obtain ⟨b,hb,hrb⟩ := analytic_series_remainder (g.evenOp_analytic c R 0 (mem_ball_self hR))
  obtain ⟨d,hd,hrd⟩ := analytic_series_remainder (g.oddOp_analytic c R 0 (mem_ball_self hR))
  refine ⟨a,b,d,?_,fun N => ?_⟩
  · filter_upwards [ha,hb,hd] with e ha' hb' hd' ζ he
    simpa only [projectiveOp,he] using power_series_smul_sum a b d (g.admittance c ζ) (g.impedance c ζ) e ha' hb' hd'
  · obtain ⟨A,hA,ha'⟩ := hra N
    obtain ⟨D,hD,hd'⟩ := hrd N
    obtain ⟨B',hB,hb'⟩ := hrb N
    let C := max A (max B' D)
    refine ⟨C,hA.trans_le (le_max_left _ _),?_⟩
    filter_upwards [ha',hb',hd'] with e ha'' hb'' hd'' ζ he
    rw [power_series_partial_distrib a b d (g.admittance c ζ) (g.impedance c ζ) e N,projectiveOp,he]
    exact projective_norm_remainder _ _ _ _ _ _ _ _ C (‖e‖^N)
      (ha''.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (hb''.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)))
      (hd''.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)))

end M15.Normalized.ComplexGeometry.LogGeometry
