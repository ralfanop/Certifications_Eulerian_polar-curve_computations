import M15_V590M_HilbertKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory Filter
open scoped ENNReal
namespace M15.Jost522.Fredholm

def weight (s x : ℝ) : ℝ := Real.exp (s*|x|)
def weightMeasure (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (weight (2*s) x))

abbrev WeightedL2 (s : ℝ) := Ltwo (weightMeasure s)

theorem weight_pos (s x : ℝ) : 0 < weight s x := Real.exp_pos _
theorem weight_cont (s : ℝ) : Continuous (weight s) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_abs)
theorem weight_add (s t x : ℝ) : weight (s+t) x = weight s x*weight t x := by
  unfold weight
  rw [← Real.exp_add]
  ring_nf
theorem weight_zero (x : ℝ) : weight 0 x = 1 := by simp [weight]
theorem weight_sq (s x : ℝ) : weight s x^2 = weight (2*s) x := by
  rw [pow_two,← weight_add]
  ring_nf

theorem ae_weightMeasure (s : ℝ) {p : ℝ → Prop} :
    (∀ᵐ x ∂weightMeasure s, p x) ↔ ∀ᵐ x ∂volume, p x := by
  rw [weightMeasure,ae_withDensity_iff ((weight_cont _).measurable.ennreal_ofReal)]
  exact ⟨fun h => h.mono fun x hx => hx (ENNReal.ofReal_ne_zero_iff.mpr (weight_pos _ _)),
    fun h => h.mono fun _ hx _ => hx⟩

theorem weightMeasure_zero : weightMeasure 0 = volume := by
  simp [weightMeasure,weight]

theorem integrable_weight_neg {s : ℝ} (hs : s < 0) : Integrable (weight s) volume := by
  rw [← integrableOn_univ,← (Set.Iic_union_Ioi (a:=(0:ℝ)))]
  apply IntegrableOn.union
  · apply (integrableOn_exp_mul_Iic (a:=-s) (by linarith) 0).congr_fun
    · intro x hx
      simp [weight,abs_of_nonpos (mem_Iic.mp hx),mul_neg,neg_mul]
    · exact measurableSet_Iic
  · apply (integrableOn_exp_mul_Ioi hs 0).congr_fun
    · intro x hx
      simp [weight,abs_of_pos (mem_Ioi.mp hx)]
    · exact measurableSet_Ioi

instance weightMeasure_finite : IsFiniteMeasure (weightMeasure (-1)) :=
  isFiniteMeasure_withDensity_ofReal (integrable_weight_neg (by norm_num : 2*(-1:ℝ)<0)).hasFiniteIntegral

theorem weight_integrable_iff (s : ℝ) (f : ℝ → ℝ) (_hf : AEStronglyMeasurable f (weightMeasure s)) :
    Integrable f (weightMeasure s) ↔ Integrable (fun x => weight (2*s) x*f x) volume := by
  rw [weightMeasure]
  rw [integrable_withDensity_iff_integrable_smul' ((weight_cont _).measurable.ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_pos _ _).le,smul_eq_mul]

theorem weighted_norm_sq {s : ℝ} (f : WeightedL2 s) :
    ‖f‖^2 = ∫ x, weight (2*s) x * ‖f x‖^2 := by
  rw [ltwo_norm_sq]
  change (∫ x, ‖f x‖^2 ∂volume.withDensity (fun x => ENNReal.ofReal (weight (2*s) x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
      ((weight_cont _).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [ENNReal.toReal_ofReal (weight_pos _ _).le,smul_eq_mul])

theorem weight_norm_mul (s t : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weight (2*t) x * ‖(weight (s-t) x:ℂ)*f x‖^2 = weight (2*s) x*‖f x‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_pos _ _).le,mul_pow,weight_sq,← mul_assoc,← weight_add]
  congr 2
  ring

theorem weightTransfer_mem (s t : ℝ) (f : WeightedL2 s) :
    MemLp (fun x => (weight (s-t) x:ℂ)*f x) 2 (weightMeasure t) := by
  have hm : StronglyMeasurable (fun x => (weight (s-t) x:ℂ)*f x) :=
    (Complex.continuous_ofReal.comp (weight_cont _)).stronglyMeasurable.mul (Lp.stronglyMeasurable f)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hf := (Lp.memLp f).integrable_norm_pow (p:=2) (by decide)
  have h1 := (weight_integrable_iff s _ hf.aestronglyMeasurable).mp hf
  apply (weight_integrable_iff t _ (hm.norm.pow 2).aestronglyMeasurable).mpr
  exact h1.congr (ae_of_all _ fun x => (weight_norm_mul s t f x).symm)

def weightTransferLinear (s t : ℝ) : WeightedL2 s →ₗ[ℂ] WeightedL2 t where
  toFun f := (weightTransfer_mem s t f).toLp _
  map_add' f g := by
    apply Lp.ext
    have h := (ae_weightMeasure t).mpr ((ae_weightMeasure s).mp (Lp.coeFn_add f g))
    filter_upwards [(weightTransfer_mem s t (f+g)).coeFn_toLp,
      (weightTransfer_mem s t f).coeFn_toLp,(weightTransfer_mem s t g).coeFn_toLp,h,
      Lp.coeFn_add ((weightTransfer_mem s t f).toLp _) ((weightTransfer_mem s t g).toLp _)] with x hfg hf hg hab hadd
    rw [hfg,hadd,Pi.add_apply,hf,hg,hab,Pi.add_apply,mul_add]
  map_smul' z f := by
    apply Lp.ext
    have h := (ae_weightMeasure t).mpr ((ae_weightMeasure s).mp (Lp.coeFn_smul z f))
    filter_upwards [(weightTransfer_mem s t (z • f)).coeFn_toLp,(weightTransfer_mem s t f).coeFn_toLp,h,
      Lp.coeFn_smul z ((weightTransfer_mem s t f).toLp _)] with x hzf hf hab hsm
    simp only [RingHom.id_apply]
    rw [hzf,hsm,Pi.smul_apply,hf,hab,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

theorem weightTransfer_ae (s t : ℝ) (f : WeightedL2 s) :
    (fun x => weightTransferLinear s t f x) =ᵐ[weightMeasure t]
      fun x => (weight (s-t) x:ℂ)*f x :=
  (weightTransfer_mem s t f).coeFn_toLp

theorem weightTransfer_norm_sq (s t : ℝ) (f : WeightedL2 s) :
    ‖weightTransferLinear s t f‖^2 = ‖f‖^2 := by
  rw [weighted_norm_sq,weighted_norm_sq]
  apply integral_congr_ae
  filter_upwards [(ae_weightMeasure t).mp (weightTransfer_ae s t f)] with x hx
  rw [hx,weight_norm_mul]

def weightTransfer (s t : ℝ) : WeightedL2 s →ₗᵢ[ℂ] WeightedL2 t where
  toLinearMap := weightTransferLinear s t
  norm_map' f := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (weightTransfer_norm_sq s t f).le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (weightTransfer_norm_sq s t f).ge)

theorem weightTransfer_inverse (s t : ℝ) (f : WeightedL2 s) :
    weightTransferLinear t s (weightTransferLinear s t f) = f := by
  apply Lp.ext
  filter_upwards [weightTransfer_ae t s (weightTransferLinear s t f),
    (ae_weightMeasure s).mpr ((ae_weightMeasure t).mp (weightTransfer_ae s t f))] with x h1 h2
  rw [h1,h2,← mul_assoc,← Complex.ofReal_mul,← weight_add,show t-s+(s-t)=0 by ring,weight_zero,Complex.ofReal_one,one_mul]

def weightUnitary (s t : ℝ) : WeightedL2 s ≃ₗᵢ[ℂ] WeightedL2 t :=
  LinearIsometryEquiv.ofSurjective (weightTransfer s t) (fun g =>
    ⟨weightTransfer t s g,weightTransfer_inverse t s g⟩)

theorem weightUnitary_ae (s t : ℝ) (f : WeightedL2 s) :
    (fun x => weightUnitary s t f x) =ᵐ[weightMeasure t] fun x => (weight (s-t) x:ℂ)*f x :=
  weightTransfer_ae s t f

end M15.Jost522.Fredholm
