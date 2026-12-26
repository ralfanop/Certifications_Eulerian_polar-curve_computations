import M15_V574G_OutgoingObstruction

/-! The same real-coordinate failure holds already at z=0, with the
actual uncoupled normalized Eulerian potential v, not merely v+W. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology
namespace M15.Normalized.Generator
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
open M15.Jost522.Fredholm.Parametric (couplingWeight)
variable (g : Generator)
local notation "ν" => g.scatteringProfile.measure

theorem mv_lower_bound (x : ℝ) : (1:ℝ)/5 ≤ g.scatteringProfile.mv x := by
  unfold Profile.mv
  have h : 0 < g.scatteringProfile.density x := g.scatteringProfile.density_pos x
  apply (le_div_iff₀ h).mpr
  change (1:ℝ)/5*(g.v x+g.W x) ≤ g.v x
  linarith [g.W_le x]

theorem mv_strict_pos (x : ℝ) : 0 < g.scatteringProfile.mv x :=
  lt_of_lt_of_le (by norm_num) (g.mv_lower_bound x)

theorem uncoupled_weight (σ : ℝ) (x : ℝ) :
    couplingWeight g.scatteringProfile σ 0 x = (g.scatteringProfile.mv x:ℂ) := by
  simp [couplingWeight]

def uncoupledSource (q : ℂ) (x : ℝ) : ℂ :=
    compactSource q x/(g.scatteringProfile.mv x:ℂ)

theorem uncoupledSource_L2 (q : ℂ) (hq : q ∈ lowerHalf) :
    MemLp (g.uncoupledSource q) 2 ν := by
  apply MemLp.of_bound (p:=2) (C:=5*Real.exp (-q.im))
  · exact (((compactSource_meas q).measurable.div
      (Complex.continuous_ofReal.measurable.comp g.scatteringProfile.mv_meas.measurable)).stronglyMeasurable).aestronglyMeasurable
  · exact ae_of_all _ fun x => by
      rw [uncoupledSource,norm_div,Complex.norm_real,Real.norm_of_nonneg (g.mv_strict_pos x).le]
      have h := div_le_div_of_nonneg_left (Real.exp_nonneg (-q.im)) (by norm_num : (0:ℝ)<1/5) (g.mv_lower_bound x)
      calc
        _ ≤ Real.exp (-q.im)/g.scatteringProfile.mv x :=
          div_le_div_of_nonneg_right (compactSource_bound q hq x) (g.mv_strict_pos x).le
        _ ≤ _ := by linarith

theorem uncoupledSource_cancel (q : ℂ) (σ x : ℝ) :
    couplingWeight g.scatteringProfile σ 0 x * g.uncoupledSource q x = compactSource q x := by
  rw [g.uncoupled_weight,uncoupledSource]
  have hn : (g.scatteringProfile.mv x:ℂ) ≠ 0 := by exact_mod_cast (g.mv_strict_pos x).ne'
  field_simp [hn]

theorem no_uncoupled_weighted_outgoing_operator (q : ℂ) (hq : q ∈ lowerHalf) (σ : ℝ) :
    ¬ ∃ A : Ltwo ν →L[ℂ] Ltwo ν, ∀ f : Ltwo ν,
        (fun x => A f x) =ᵐ[ν] fun x => ∫ y, outgoingRaw q x y*couplingWeight g.scatteringProfile σ 0 y*f y ∂ν := by
  rintro ⟨A,hA⟩
  let h := g.uncoupledSource_L2 q hq
  let f := h.toLp (g.uncoupledSource q)
  have he : (fun x => A f x) =ᵐ[ν] g.compactAction q := by
    filter_upwards [hA f] with x hx
    rw [hx,compactAction]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with y hy
    rw [show f y = g.uncoupledSource q y from hy,mul_assoc,g.uncoupledSource_cancel q σ y,g.profile_total_weight,mul_one]
  exact g.compactAction_not_L2 q hq ((memLp_congr_ae he).mp (Lp.memLp (A f)))

end M15.Normalized.Generator
