import M15_Jost522_ConcretePais

/-! The bounded Volterra solution is unique: each iterate of the
homogeneous difference carries a factorial majorant. -/
noncomputable section
set_option maxHeartbeats 600000
open MeasureTheory Set Filter Topology
namespace M15.Jost522.Fredholm

def terminal (g : ℝ → ℂ) : (n : ℕ) → ℝ → TupleSpace n → ℂ
  | 0, x, _ => g x
  | n+1, _, a => g (a (Fin.last n))

theorem terminal_cons (g : ℝ → ℂ) (n : ℕ) (x y : ℝ) (a : TupleSpace n) :
    terminal g (n+1) x (Fin.cons y a) = terminal g n y a := by
  cases n with
  | zero => simp [terminal]
  | succ n => change g (Fin.cons (α := fun _ => ℝ) y a (Fin.last n).succ) = g (a (Fin.last n)); rw [Fin.cons_succ]

theorem terminal_meas (g : ℝ → ℂ) (hg : StronglyMeasurable g) (n : ℕ) (x : ℝ) :
    StronglyMeasurable (terminal g n x) := by
  cases n with
  | zero => exact stronglyMeasurable_const
  | succ n => exact hg.comp_measurable (measurable_pi_apply _)

theorem terminal_bound (g : ℝ → ℂ) (K : ℝ) (hK : ∀ x, ‖g x‖ ≤ K)
    (n : ℕ) (x : ℝ) (a : TupleSpace n) : ‖terminal g n x a‖ ≤ K := by
  cases n <;> exact hK _

def homogeneousIter (ν : Measure ℝ) (U g : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => g
  | n+1 => fun x => ∫ y, gapKernel x y*U y*homogeneousIter ν U g n y ∂ν

theorem homogeneous_path_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U g : ℝ → ℂ) (hU : Continuous U) (hg : StronglyMeasurable g)
    (C K : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (hK : ∀ x, ‖g x‖ ≤ K) (n : ℕ) (x : ℝ) :
    Integrable (fun a => pathProduct U n x a * terminal g n x a) (productMeasure n ν) := by
  apply (integrable_const (C^n*K)).mono'
  · exact (((pathProduct_cont U hU n).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
      (terminal_meas g hg n x)).aestronglyMeasurable
  · exact ae_of_all _ fun a => by
      rw [norm_mul]
      exact mul_le_mul (pathProduct_bound U C hC n x a) (terminal_bound g K hK n x a)
        (norm_nonneg _) (pow_nonneg ((norm_nonneg (U 0)).trans (hC 0)) _)

theorem homogeneous_iterate_integral (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U g : ℝ → ℂ) (hU : Continuous U) (hg : StronglyMeasurable g)
    (C K : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (hK : ∀ x, ‖g x‖ ≤ K) (n : ℕ) (x : ℝ) :
    homogeneousIter ν U g n x =
      ∫ a, pathProduct U n x a * terminal g n x a ∂productMeasure n ν := by
  induction n generalizing x with
  | zero => simp [homogeneousIter,pathProduct,terminal,integral_const,productMeasure_mass]
  | succ n ih =>
    rw [homogeneousIter,integral_tuple_cons ν _
      (homogeneous_path_integrable ν U g hU hg C K hC hK _ x)]
    simp_rw [pathProduct_cons,terminal_cons,mul_assoc,integral_const_mul,← ih]

theorem homogeneous_iterate_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U g : ℝ → ℂ) (hU : Continuous U) (hg : StronglyMeasurable g)
    (C K : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (hK : ∀ x, ‖g x‖ ≤ K) (n : ℕ) (x : ℝ) :
    ‖homogeneousIter ν U g n x‖ ≤ K*((C*ν.real univ)^n/(n.factorial : ℝ)) := by
  rw [homogeneous_iterate_integral ν U g hU hg C K hC hK]
  let s := strictChamber (Equiv.refl (Fin n))
  have he : ∫ a, pathProduct U n x a * terminal g n x a ∂productMeasure n ν =
      ∫ a in s, pathProduct U n x a * terminal g n x a ∂productMeasure n ν := by
    rw [← integral_indicator (strictChamber_measurable _)]
    apply integral_congr_ae
    filter_upwards [] with a
    by_cases ha : a ∈ s
    · rw [indicator_of_mem ha]
    · rw [indicator_of_not_mem ha,pathProduct_zero_nonordered U n x a (by simpa [s,strictChamber] using ha),zero_mul]
  rw [he]
  have hC0 : 0 ≤ C := (norm_nonneg (U 0)).trans (hC 0)
  have hK0 : 0 ≤ K := (norm_nonneg (g 0)).trans (hK 0)
  calc
    _ ≤ (C^n*K) * (productMeasure n ν).real s :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun a _ => by
        rw [norm_mul]
        exact mul_le_mul (pathProduct_bound U C hC n x a) (terminal_bound g K hK n x a)
          (norm_nonneg _) (pow_nonneg hC0 _))
    _ ≤ (C^n*K) * ((ν.real univ)^n/(n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (strictChamber_factorial_bound n ν) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem homogeneous_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (U g : ℝ → ℂ) (hU : Continuous U) (hg : StronglyMeasurable g)
    (C K : ℝ) (hC : ∀ x, ‖U x‖ ≤ C) (hK : ∀ x, ‖g x‖ ≤ K)
    (he : ∀ x, g x = ∫ y, gapKernel x y*U y*g y ∂ν) : g = 0 := by
  have hiter (n : ℕ) : homogeneousIter ν U g n = g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      rw [homogeneousIter,ih]
      exact (he x).symm
  have ht := ((Real.summable_pow_div_factorial (C*ν.real univ)).mul_left K).tendsto_atTop_zero
  funext x
  have hle : ‖g x‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => by
    rw [← hiter n]
    exact homogeneous_iterate_bound ν U g hU hg C K hC hK n x)
  exact norm_le_zero_iff.mp hle

end M15.Jost522.Fredholm
