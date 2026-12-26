import M15_V607E_ActualVolterraTail
import M15_V590J_RayODE

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour M15.VolterraRemainder
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

/-- The causal normalized momentum kernel. The max extension is
irrelevant on the integration ray and gives a continuous bounded kernel
on the whole real plane. -/
def momentumKernel (t u : ℝ) : ℂ :=
  Complex.exp (2*I*q*(d.coordinate (max t u)-d.coordinate t))

theorem momentumKernel_cont :
    Continuous (fun z : ℝ × ℝ => d.momentumKernel z.1 z.2) := by
  unfold momentumKernel
  exact (continuous_const.mul ((d.coordinate_cont.comp (continuous_fst.max continuous_snd)).sub
    (d.coordinate_cont.comp continuous_fst))).cexp

theorem momentumKernel_bound (t u : ℝ) : ‖d.momentumKernel t u‖ ≤ 1 :=
  exp_projected_bound q _ (d.coordinate_order _ _ (le_max_left t u))

def momentumPicard (x : ℝ) (N : ℕ) : ℂ :=
  applyKernel (volume.restrict (Ioi x)) d.momentumKernel
    (fun u => d.weight u/q) (d.actualPicard x N) x

theorem momentum_exact {x : ℝ} (hx : d.R ≤ x) :
    d.modTail x/q = applyKernel (volume.restrict (Ioi x)) d.momentumKernel
      (fun u => d.weight u/q) d.normalizedJost x := by
  rw [d.modTail_integral,div_eq_mul_inv,← integral_mul_const]
  unfold applyKernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change (Complex.exp (2*I*q*(d.coordinate u-d.coordinate x))*d.source u)*q⁻¹ =
    Complex.exp (2*I*q*(d.coordinate (max x u)-d.coordinate x))*(d.weight u/q*d.normalizedJost u)
  rw [max_eq_right (show x < u from hu).le,source,
    indicator_of_mem (show u ∈ Ioi d.R from hx.trans_lt hu)]
  ring

/-- An additional factor of the physical mass is gained in the
normalized momentum remainder. -/
theorem momentumPicard_error {x : ℝ} (hx : d.R ≤ x)
    (hsmall : d.physicalMass x/‖q‖ ≤ 1/2) (N : ℕ) :
    ‖d.modTail x/q - d.momentumPicard x N‖ ≤ 2*(d.physicalMass x/‖q‖)^(N+2) := by
  let A := d.physicalMass x/‖q‖
  let p := d.actualPicard x N
  have hA : 0 ≤ A := div_nonneg (d.physicalMass_nonneg x) (norm_nonneg q)
  have he := d.actualPicard_error hx hsmall N
  have hs : ∀ᵐ u ∂volume.restrict (Ioi x), u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  let B := ∑' m : ℕ, ((d.C/‖q‖)*d.measure.real univ)^m/(m.factorial:ℝ)
  have hB : 0 ≤ B := (norm_nonneg (d.normalizedJost x)).trans (d.normalizedJost_bounded x)
  have hpb (u : ℝ) (hu : u ∈ Ici x) : ‖p u‖ ≤ B+2*A^(N+1) := by
    calc
      _ = ‖d.normalizedJost u-(d.normalizedJost u-p u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖d.normalizedJost u‖+‖d.normalizedJost u-p u‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (d.normalizedJost_bounded u) (he u hu)
  have hp : StronglyMeasurable p :=
    picard_meas _ _ _ d.kernel.cont.stronglyMeasurable (d.weight_cont.div_const q).stronglyMeasurable N
  rw [momentum_exact d hx,momentumPicard]
  have hsub := applyKernel_sub (volume.restrict (Ioi x)) d.momentumKernel
    (fun u => d.weight u/q) d.normalizedJost p d.momentumKernel_cont.stronglyMeasurable
    d.momentumKernel_bound (d.actualWeight_integrable hx) d.normalizedJost_meas hp
    hB (by positivity : 0 ≤ B+2*A^(N+1))
    (hs.mono (fun u _ => d.normalizedJost_bounded u)) (hs.mono hpb) x
  change ‖applyKernel (volume.restrict (Ioi x)) d.momentumKernel (fun u => d.weight u/q)
    d.normalizedJost x-applyKernel (volume.restrict (Ioi x)) d.momentumKernel
    (fun u => d.weight u/q) p x‖ ≤ _
  rw [hsub]
  have hh := applyKernel_bound (volume.restrict (Ioi x)) d.momentumKernel
    (fun u => d.weight u/q) (fun u => d.normalizedJost u-p u) d.momentumKernel_cont.stronglyMeasurable
    d.momentumKernel_bound (d.actualWeight_integrable hx) (d.normalizedJost_meas.sub hp)
    (E:=2*A^(N+1)) (by positivity) (hs.mono he) x
  rw [actualWeight_mass] at hh
  exact hh.trans_eq (by unfold A; rw [show N+2=(N+1)+1 by omega,pow_succ]; ring)

end M15.Normalized.ComplexGeometry.RayData
