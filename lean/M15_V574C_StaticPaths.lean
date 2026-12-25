import M15_V574C_StaticSeries

/-! All finite Volterra iterates in the static half-line problem. The
weighted measure may have infinite total mass: integrability is proved
using the integrable diagonal, not an assumed finite mass. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
variable (gen : Generator)
local notation "ω" => gen.staticMassMeasure

instance staticProduct_sigmaFinite (n : ℕ) : SigmaFinite (productMeasure n ω) := by
  unfold productMeasure
  infer_instance

def staticGap (x y : ℝ) : ℝ := gen.staticJ y-gen.staticJ (max x y)

theorem staticGap_nonneg (x y : ℝ) : 0 ≤ gen.staticGap x y :=
  sub_nonneg.mpr (gen.staticJ_antitone (le_max_right _ _))

theorem staticGap_le (x y : ℝ) : gen.staticGap x y ≤ gen.staticJ y :=
  sub_le_self _ (gen.staticJ_nonneg _)

theorem staticGap_zero {x y : ℝ} (h : x ≤ y) : gen.staticGap x y = 0 := by
  simp [staticGap,max_eq_right h]

theorem staticGap_above {x y : ℝ} (h : y ≤ x) :
    gen.staticGap x y = gen.staticJ y-gen.staticJ x := by rw [staticGap,max_eq_left h]

theorem staticGap_meas : Measurable (fun xy : ℝ × ℝ => gen.staticGap xy.1 xy.2) :=
  (gen.staticJ_meas.comp measurable_snd).sub (gen.staticJ_meas.comp (measurable_fst.max measurable_snd))

def staticPath : (n : ℕ) → ℝ → TupleSpace n → ℝ
  | 0, _, _ => 1
  | n+1, x, a => gen.staticGap x (a (Fin.last n)) *
      staticPath n (a (Fin.last n)) (fun j => a j.castSucc)

theorem staticPath_snoc (n : ℕ) (x y : ℝ) (a : TupleSpace n) :
    gen.staticPath (n+1) x (Fin.snoc a y) = gen.staticGap x y*gen.staticPath n y a := by
  simp [staticPath,Fin.snoc_last,Fin.snoc_castSucc]

theorem staticPath_meas (n : ℕ) :
    Measurable (fun xa : ℝ × TupleSpace n => gen.staticPath n xa.1 xa.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hl : Measurable (fun xa : ℝ × TupleSpace (n+1) => xa.2 (Fin.last n)) :=
      (measurable_pi_apply _).comp measurable_snd
    have ht : Measurable (fun xa : ℝ × TupleSpace (n+1) => fun j : Fin n => xa.2 j.castSucc) :=
      measurable_pi_lambda _ (fun j => (measurable_pi_apply _).comp measurable_snd)
    exact (gen.staticGap_meas.comp (measurable_fst.prodMk hl)).mul (ih.comp (hl.prodMk ht))

theorem staticPath_nonneg (n : ℕ) (x : ℝ) (a : TupleSpace n) : 0 ≤ gen.staticPath n x a := by
  induction n generalizing x with
  | zero => norm_num [staticPath]
  | succ n ih => exact mul_nonneg (gen.staticGap_nonneg _ _) (ih _ _)

theorem staticPath_bound (n : ℕ) (x : ℝ) (a : TupleSpace n) :
    gen.staticPath n x a ≤ ∏ i, gen.staticJ (a i) := by
  induction n generalizing x with
  | zero => simp [staticPath]
  | succ n ih =>
    rw [staticPath,Fin.prod_univ_castSucc,mul_comm (∏ i : Fin n, gen.staticJ (a i.castSucc))]
    exact mul_le_mul (gen.staticGap_le _ _) (ih _ _) (gen.staticPath_nonneg _ _ _) (gen.staticJ_nonneg _)

theorem staticPath_integrable (n : ℕ) (x : ℝ) :
    Integrable (gen.staticPath n x) (productMeasure n ω) :=
  (gen.staticDiagonal_product_integrable n).mono'
    ((gen.staticPath_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (gen.staticPath_nonneg n x a)]; exact gen.staticPath_bound n x a)

theorem staticPath_formula (n : ℕ) (x : ℝ) (a : TupleSpace (n+1)) :
    gen.staticPath (n+1) x a = gen.staticGap x (a (Fin.last n)) *
      ∏ j : Fin n, gen.staticGap (a j.succ) (a j.castSucc) := by
  induction n generalizing x with
  | zero => simp [staticPath]
  | succ n ih =>
    rw [staticPath,ih (a (Fin.last (n+1))) (fun j => a j.castSucc),Fin.prod_univ_castSucc]
    have hS : (Fin.last n).succ = Fin.last (n+1) := by ext; rfl
    have hC (j : Fin n) : j.castSucc.succ = j.succ.castSucc := by ext; rfl
    simp only [hC,hS]
    ring

theorem staticPath_zero_nonordered (n : ℕ) (x : ℝ) (a : TupleSpace (n+1))
    (h : ¬ StrictMono a) : gen.staticPath (n+1) x a = 0 := by
  rw [Fin.strictMono_iff_lt_succ] at h
  push_neg at h
  obtain ⟨j,hj⟩ := h
  rw [gen.staticPath_formula,Finset.prod_eq_zero (Finset.mem_univ j) (gen.staticGap_zero hj),mul_zero]

theorem staticPath_bound_minor (n : ℕ) (x : ℝ) (a : TupleSpace (n+1)) :
    gen.staticPath (n+1) x a ≤ (gen.staticMinor a).re := by
  by_cases h : StrictMono a
  · rw [gen.staticPath_formula,staticMinor,static_ordered_minor gen.staticJ n a h.monotone]
    have hg (j : Fin n) : gen.staticGap (a j.succ) (a j.castSucc) =
        gen.staticJ (a j.castSucc)-gen.staticJ (a j.succ) := gen.staticGap_above (h.monotone (Fin.castSucc_le_succ j))
    simp_rw [hg]
    have hc : (gen.staticJ (a (Fin.last n)):ℂ)*∏ j : Fin n,
        ((gen.staticJ (a j.castSucc):ℂ)-(gen.staticJ (a j.succ):ℂ)) =
        ((gen.staticJ (a (Fin.last n))*∏ j : Fin n,
          (gen.staticJ (a j.castSucc)-gen.staticJ (a j.succ)):ℝ):ℂ) := by push_cast; rfl
    rw [hc,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_right (gen.staticGap_le _ _)
    exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (gen.staticJ_antitone (h.monotone (Fin.castSucc_le_succ j)))
  · rw [gen.staticPath_zero_nonordered n x a h]
    exact (gen.staticMinor_real_nonneg n a).2

theorem static_integral_tuple_snoc {n : ℕ} (f : TupleSpace (n+1) → ℝ)
    (hf : Integrable f (productMeasure (n+1) ω)) :
    ∫ a, f a ∂productMeasure (n+1) ω =
      ∫ y, ∫ a, f (Fin.snoc a y) ∂productMeasure n ω ∂ω := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hp : MeasurePreserving e (productMeasure (n+1) ω) ((ω).prod (productMeasure n ω)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ω) (Fin.last n)
  have he : ∀ b : ℝ × TupleSpace n, e.symm b = Fin.snoc b.2 b.1 := by
    intro b
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_last']
  have hs := hp.symm e
  have hi : Integrable (f ∘ e.symm) ((ω).prod (productMeasure n ω)) :=
    (hs.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  calc
    _ = ∫ b, f (e.symm b) ∂(ω).prod (productMeasure n ω) := (hs.integral_comp' f).symm
    _ = ∫ y, ∫ a, f (e.symm (y,a)) ∂productMeasure n ω ∂ω := integral_prod _ hi
    _ = _ := by simp_rw [he]

def staticIter : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => ∫ y, gen.staticGap x y * staticIter n y ∂ω

theorem staticIter_integral (n : ℕ) (x : ℝ) :
    gen.staticIter n x = ∫ a, gen.staticPath n x a ∂productMeasure n ω := by
  induction n generalizing x with
  | zero => simp [staticIter,staticPath,integral_const,productMeasure,Measure.pi_univ,measureReal_def]
  | succ n ih =>
    rw [staticIter,gen.static_integral_tuple_snoc _ (gen.staticPath_integrable _ x)]
    simp_rw [gen.staticPath_snoc,integral_const_mul,← ih]

theorem staticIter_meas (n : ℕ) : StronglyMeasurable (gen.staticIter n) := by
  rw [show gen.staticIter n = _ from funext (gen.staticIter_integral n)]
  exact (gen.staticPath_meas n).stronglyMeasurable.integral_prod_right'

theorem staticIter_nonneg (n : ℕ) (x : ℝ) : 0 ≤ gen.staticIter n x := by
  rw [gen.staticIter_integral]
  exact integral_nonneg (gen.staticPath_nonneg n x)

end M15.Normalized.Generator
