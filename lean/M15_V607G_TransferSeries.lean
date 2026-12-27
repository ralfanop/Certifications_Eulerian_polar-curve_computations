import M15_V607G_MixedEndpoint
import M15_V607G_OperatorQuadratic

/-! Exact all-radial-order transfer to the global scalar ratios and
weighted resolvent. Denominator conditions are explicit; at each
sufficiently small fixed frequency they hold eventually along the
convergent truncations. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Normalized.ComplexGeometry
open RayData M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

theorem fixed_ray_normalized_nonzero {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ T : ℝ, 0 < T ∧ ∀ x ≥ T,
      ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
      ∀ u ≥ x, d.normalizedJost u ≠ 0 := by
  obtain ⟨T,C,hT,hC,h⟩ := fixed_ray_mass_small hk hn c 0
  refine ⟨T,hT,fun x hx d hd u hu => ?_⟩
  have hquarter := (h x hx d hd).1
  have hbound := d.actualPicard_error hd (hquarter.trans (by norm_num : (1/4:ℝ)≤1/2)) 0 u hu
  change ‖d.normalizedJost u-1‖ ≤ 2*(d.physicalMass x/‖I/((scaledGenerator k hk.le n).distance x:ℂ)‖)^1 at hbound
  rw [pow_one] at hbound
  intro hzero
  rw [hzero,zero_sub,norm_neg,norm_one] at hbound
  linarith

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem transferImpedance_norm (e : ℂ) (s : ℝ) (ell mu : ℂ)
    (h : g.transferA c e s ell ≠ 0) (h' : g.transferA c e s mu ≠ 0) :
    ‖g.transferImpedance c e s ell-g.transferImpedance c e s mu‖ =
      ‖ell-mu‖/(‖g.transferA c e s ell‖*‖g.transferA c e s mu‖) := by
  rw [g.transferImpedance_difference c e s ell mu h h',norm_div,norm_mul]

theorem transferAdmittance_norm (e : ℂ) (s : ℝ) (ell mu : ℂ)
    (h : g.transferB c e s ell ≠ 0) (h' : g.transferB c e s mu ≠ 0) :
    ‖g.transferAdmittance c e s ell-g.transferAdmittance c e s mu‖ =
      ‖ell-mu‖/(‖g.transferB c e s ell‖*‖g.transferB c e s mu‖) := by
  rw [g.transferAdmittance_difference c e s ell mu h h',norm_div,norm_mul,norm_sub_rev mu ell]

def transferOp (R : ℝ) (e : ℂ) (s : ℝ) (ell : ℂ) : g.CoreOp c R :=
  g.crossOp c R e+g.transferAdmittance c e s ell • g.evenOp c R e+
    g.transferImpedance c e s ell • g.oddOp c R e

theorem transferOp_norm (R : ℝ) (e : ℂ) (s : ℝ) (ell mu : ℂ)
    (hA : g.transferA c e s ell ≠ 0) (hA' : g.transferA c e s mu ≠ 0)
    (hB : g.transferB c e s ell ≠ 0) (hB' : g.transferB c e s mu ≠ 0) :
    ‖g.transferOp c R e s ell-g.transferOp c R e s mu‖ ≤
      ‖ell-mu‖/(‖g.transferB c e s ell‖*‖g.transferB c e s mu‖)*‖g.evenOp c R e‖+
      ‖ell-mu‖/(‖g.transferA c e s ell‖*‖g.transferA c e s mu‖)*‖g.oddOp c R e‖ := by
  unfold transferOp
  rw [show g.crossOp c R e+g.transferAdmittance c e s ell • g.evenOp c R e+
      g.transferImpedance c e s ell • g.oddOp c R e-
      (g.crossOp c R e+g.transferAdmittance c e s mu • g.evenOp c R e+
      g.transferImpedance c e s mu • g.oddOp c R e)=
    (g.transferAdmittance c e s ell-g.transferAdmittance c e s mu) • g.evenOp c R e+
    (g.transferImpedance c e s ell-g.transferImpedance c e s mu) • g.oddOp c R e by
      simp only [sub_smul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add
    (ContinuousLinearMap.opNorm_smul_le (g.transferAdmittance c e s ell-g.transferAdmittance c e s mu) (g.evenOp c R e))
    (ContinuousLinearMap.opNorm_smul_le (g.transferImpedance c e s ell-g.transferImpedance c e s mu) (g.oddOp c R e))).trans_eq ?_)
  rw [g.transferAdmittance_norm c e s ell mu hB hB',g.transferImpedance_norm c e s ell mu hA hA']

theorem transferA_cont (e : ℂ) (s : ℝ) : Continuous (g.transferA c e s) := by
  unfold transferA
  fun_prop

theorem transferB_cont (e : ℂ) (s : ℝ) : Continuous (g.transferB c e s) := by
  unfold transferB
  fun_prop

theorem transferImpedance_contAt (e : ℂ) (s : ℝ) {ell : ℂ} (h : g.transferA c e s ell ≠ 0) :
    ContinuousAt (g.transferImpedance c e s) ell :=
  (g.transferB_cont c e s).continuousAt.div (g.transferA_cont c e s).continuousAt h

theorem transferAdmittance_contAt (e : ℂ) (s : ℝ) {ell : ℂ} (h : g.transferB c e s ell ≠ 0) :
    ContinuousAt (g.transferAdmittance c e s) ell :=
  (g.transferA_cont c e s).continuousAt.div (g.transferB_cont c e s).continuousAt h

theorem transferOp_contAt (R : ℝ) (e : ℂ) (s : ℝ) {ell : ℂ}
    (hA : g.transferA c e s ell ≠ 0) (hB : g.transferB c e s ell ≠ 0) :
    ContinuousAt (g.transferOp c R e s) ell :=
  (continuousAt_const.add ((g.transferAdmittance_contAt c e s hB).smul continuousAt_const)).add
    ((g.transferImpedance_contAt c e s hA).smul continuousAt_const)

theorem transfer_denominators_nonzero {ζ : ℂ} {s : ℝ} (hf : g.rightProper c ζ s ≠ 0)
    (hW : g.W c ζ ≠ 0) :
    g.transferA c (energy ζ) s (g.rightMom c ζ s/g.rightProper c ζ s) ≠ 0 ∧
    g.transferB c (energy ζ) s (g.rightMom c ζ s/g.rightProper c ζ s) ≠ 0 := by
  rw [g.W_center] at hW
  have hA : g.centerA c ζ ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at hW
    exact hW rfl
  have hB : g.centerB c ζ ≠ 0 := fun h => hW (by rw [h,mul_zero])
  rw [g.centerA_log_transfer c ζ s hf] at hA
  rw [g.centerB_log_transfer c ζ s hf] at hB
  exact ⟨fun h => hA (by rw [h,mul_zero]),fun h => hB (by rw [h,mul_zero])⟩

end LogGeometry

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (m : MovingFamily g c 0)

def exactLogMomentum {x : ℝ} (hx : m.cutoff < x) : ℂ :=
  I*g.movingQ x-(m.realRay hx).riccati x

def truncatedLogMomentum {x : ℝ} (hx : m.cutoff < x) (N : ℕ) : ℂ :=
  I*g.movingQ x-(m.realRay hx).radialProfileTruncation x N x/(g.generator.distance x:ℂ)^3

theorem realRay_logMomentum_global {x : ℝ} (hx : m.cutoff < x)
    (hf : (m.realRay hx).normalizedJost x ≠ 0) :
    g.rightMom c (g.movingZ x) (g.generator.distance x)/
      g.rightProper c (g.movingZ x) (g.generator.distance x) = m.exactLogMomentum hx := by
  have h := m.realRay_global hx
  rw [show g.rightMom c (g.movingZ x) (g.generator.distance x)=(m.realRay hx).spatialMomentum x from congrArg Prod.snd h,
    show g.rightProper c (g.movingZ x) (g.generator.distance x)=(m.realRay hx).jost x from congrArg Prod.fst h,
    (m.realRay hx).logarithmicMomentum_eq hf]
  rfl

theorem realRay_logMomentum_series :
    ∃ T : ℝ, 0 < T ∧ ∀ x ≥ T, ∀ hx : m.cutoff < x,
      Tendsto (m.truncatedLogMomentum hx) atTop (𝓝 (m.exactLogMomentum hx)) := by
  obtain ⟨T,hT,h⟩ := fixed_ray_radial_series g.hk g.hn c 0
  refine ⟨T,hT,fun x hx hx' => ?_⟩
  have hr : (m.realRay hx').R < x := (m.realRay_R hx').trans_lt (m.ray_lt hx')
  have hseries := (h x hx (m.realRay hx') hr x le_rfl).1
  have ht := hseries.tendsto_sum_nat
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hh : Tendsto (fun N : ℕ => (m.realRay hx').radialProfileTruncation x N x) atTop
      (𝓝 ((m.realRay hx').scaledRiccati (rayScale g.generator x) x)) := by
    exact ht'
  rw [scaledRiccati,rayScale_eq _ le_rfl] at hh
  have hp : (g.generator.distance x:ℂ) ≠ 0 := by exact_mod_cast (g.movingD_pos (m.pos_of_cutoff hx')).ne'
  have hc : Tendsto (fun _ : ℕ => I*g.movingQ x) atTop (𝓝 (I*g.movingQ x)) := tendsto_const_nhds
  have h := hc.sub (hh.div_const ((g.generator.distance x:ℂ)^3))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 hp)] at h
  exact h

theorem realRay_eventual_regular :
    ∃ T : ℝ, 0 < T ∧ ∀ x ≥ T, ∀ hx : m.cutoff < x,
      (m.realRay hx).normalizedJost x ≠ 0 ∧ g.W c (g.movingZ x) ≠ 0 := by
  obtain ⟨T,hT,h⟩ := fixed_ray_normalized_nonzero g.hk g.hn c
  have hdist : Tendsto (fun x : ℝ => 1/g.generator.distance x) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop g.hk n)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact one_div_pos.mpr (g.movingD_pos (zero_lt_one.trans_le hx))
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hdist.eventually (g.chart_W_eventually_ne c))
  refine ⟨max T S,hT.trans_le (le_max_left _ _),fun x hx hx' => ⟨?_,hS x ((le_max_right _ _).trans hx)⟩⟩
  exact h x ((le_max_left _ _).trans hx) (m.realRay hx') ((m.realRay_R hx').trans_le (m.ray_lt hx').le) x le_rfl

/-- Convergence at every sufficiently small, fixed outgoing imaginary
frequency: both scalar ratios and the weighted resolvent in operator
norm. This does not assert uniform convergence in a denominator
approaching zero, nor interchange of radial and logarithmic limits. -/
theorem realRay_global_series (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ x ≥ T, ∀ hx : m.cutoff < x,
      Tendsto (fun N : ℕ => g.transferImpedance c (LogGeometry.energy (g.movingZ x)) (g.generator.distance x)
        (m.truncatedLogMomentum hx N)) atTop (𝓝 (g.impedance c (g.movingZ x))) ∧
      Tendsto (fun N : ℕ => g.transferAdmittance c (LogGeometry.energy (g.movingZ x)) (g.generator.distance x)
        (m.truncatedLogMomentum hx N)) atTop (𝓝 (g.admittance c (g.movingZ x))) ∧
      Tendsto (fun N : ℕ => g.transferOp c R (LogGeometry.energy (g.movingZ x)) (g.generator.distance x)
        (m.truncatedLogMomentum hx N)) atTop (𝓝 (g.projectiveOp c R (g.movingZ x))) := by
  obtain ⟨T,hT,h⟩ := m.realRay_logMomentum_series
  obtain ⟨S,hS,h'⟩ := m.realRay_eventual_regular
  refine ⟨max T S,hT.trans_le (le_max_left _ _),fun x hx hx' => ?_⟩
  obtain ⟨hf,hW⟩ := h' x ((le_max_right _ _).trans hx) hx'
  have hfg : g.rightProper c (g.movingZ x) (g.generator.distance x) ≠ 0 :=
    (congrArg Prod.fst (m.realRay_global hx')).trans_ne ((m.realRay hx').jost_ne_of_normalized hf)
  obtain ⟨hA,hB⟩ := g.transfer_denominators_nonzero c hfg hW
  rw [m.realRay_logMomentum_global hx' hf] at hA hB
  have ht := h x ((le_max_left _ _).trans hx) hx'
  have hI := (g.transferImpedance_contAt c _ _ hA).tendsto.comp ht
  have hD := (g.transferAdmittance_contAt c _ _ hB).tendsto.comp ht
  unfold exactLogMomentum at hI hD
  rw [← m.realRay_impedance hx' hf] at hI
  rw [← m.realRay_admittance hx' hf] at hD
  refine ⟨hI,hD,?_⟩
  exact (tendsto_const_nhds.add (hD.smul tendsto_const_nhds)).add (hI.smul tendsto_const_nhds)

end MovingFamily
end M15.Normalized.ComplexGeometry
