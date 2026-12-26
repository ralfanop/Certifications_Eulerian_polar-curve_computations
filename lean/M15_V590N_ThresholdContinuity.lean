import M15_V590N_ThresholdVolterra

noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

abbrev ClosedWave := {q : ℂ // 0 ≤ q.im}

def zeroWave : ClosedWave := ⟨0,by simp⟩

theorem joint_kernel_cont (A : ℝ) (y : ℝ) :
    Continuous (fun p : ClosedWave × ℝ => kernelFun A p.1.val p.2 y) := by
  unfold kernelFun gapDistance
  exact (gap_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_const.sub (continuous_const.max continuous_snd)).max continuous_const))).div_const _

def iter (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (n : ℕ) (p : ClosedWave × ℝ) :=
    volterraIter (kernel A p.1.val p.1.property) (momentMeasure A base) (couplingWeight base σ c) n p.2

def major (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (n : ℕ) : ℝ :=
    ((1+‖(σ:ℂ)*c‖)*(momentMeasure A base).real univ)^n/(n.factorial:ℝ)

theorem iter_bound (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (n : ℕ) (p : ClosedWave × ℝ) :
    ‖iter A base σ c n p‖ ≤ major A base σ c n :=
  volterraIter_bound _ _ _ (couplingWeight_cont base σ c) _ (couplingWeight_norm base σ c) n p.2

theorem major_summable (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) :
    Summable (major A base σ c) := Real.summable_pow_div_factorial _

theorem iter_joint_cont (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (n : ℕ) :
    Continuous (iter A base σ c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [continuous_iff_continuousAt]
    intro p
    change Tendsto (fun r : ClosedWave × ℝ => ∫ y,
      kernelFun A r.1.val r.2 y * couplingWeight base σ c y * iter A base σ c n (r.1,y)
      ∂momentMeasure A base) (𝓝 p) (𝓝 (∫ y, kernelFun A p.1.val p.2 y *
        couplingWeight base σ c y * iter A base σ c n (p.1,y) ∂momentMeasure A base))
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (1+‖(σ:ℂ)*c‖)*major A base σ c n)
    · exact Eventually.of_forall fun r => (((kernelFun_cont A r.1.val).comp
        (continuous_const.prodMk continuous_id)).mul (couplingWeight_cont base σ c) |>.mul
          (ih.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun r => ae_of_all _ fun y => ?_
      rw [norm_mul,norm_mul]
      have h := mul_le_mul (kernelFun_norm A r.1.property r.2 y) (couplingWeight_norm base σ c y)
        (norm_nonneg _) zero_le_one
      rw [one_mul] at h
      exact mul_le_mul h (iter_bound A base σ c n (r.1,y)) (norm_nonneg _) (by positivity)
    · exact integrable_const _
    · refine ae_of_all _ fun y => ?_
      exact (((joint_kernel_cont A y).mul continuous_const).mul
        (ih.comp (continuous_fst.prodMk continuous_const))).continuousAt.tendsto

theorem sol_joint_cont (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) :
    Continuous (fun p : ClosedWave × ℝ => sol A base σ c p.1.val p.1.property p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  change Tendsto (fun r => ∑' n, iter A base σ c n r) (𝓝 p) (𝓝 (∑' n, iter A base σ c n p))
  exact tendsto_tsum_of_dominated_convergence (major_summable A base σ c)
    (fun n => (iter_joint_cont A base σ c n).continuousAt.tendsto)
    (Eventually.of_forall fun r n => iter_bound A base σ c n r)

theorem sol_at_threshold (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Tendsto (fun q : ClosedWave => sol A base σ c q.val q.property x)
      (𝓝 zeroWave) (𝓝 (sol A base σ c 0 (by simp) x)) :=
  ((sol_joint_cont A base σ c).comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

end M15.Threshold
