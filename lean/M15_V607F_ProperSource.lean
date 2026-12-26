import M15_V607F_ActualRadialCoefficients
import M15_V607F_CoefficientStability

/-! Proper-distance source operator on the real Eulerian ray. The
factor D(t)^3 is controlled by the exact D'(u)/D(u)^4 tail integral,
not by an estimate using only the left endpoint. -/
noncomputable section
set_option maxHeartbeats 800000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.Normalized.ComplexGeometry.RayData
open M15.VolterraCoefficients M15.VolterraRemainder
variable {k : ℝ} {n : ℕ} {c q : ℂ} (d : RayData k n c 0 q)

def properDensity (x u : ℝ) : ℂ :=
  let g := scaledGenerator k d.hk.le n
  (g.D u:ℂ)/(rayScale g x u:ℂ)^4

def properSource (x : ℝ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  let g := scaledGenerator k d.hk.le n
  (rayScale g x t:ℂ)^3*applyKernel (volume.restrict (Ioi x)) d.causalPhase (d.properDensity x) v t

theorem properDensity_meas (x : ℝ) : StronglyMeasurable (d.properDensity x) := by
  unfold properDensity
  dsimp only
  exact ((Complex.continuous_ofReal.comp ((scaledGenerator k d.hk.le n).D_cont)).measurable.div
    ((Complex.continuous_ofReal.comp (rayScale_cont _ x)).measurable.pow_const 4)).stronglyMeasurable

theorem properDensity_norm {x u : ℝ} (hx : 0 < x) (hu : x ≤ u) :
    ‖d.properDensity x u‖ = (scaledGenerator k d.hk.le n).D u/(scaledGenerator k d.hk.le n).distance u^4 := by
  unfold properDensity
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ((scaledGenerator k d.hk.le n).D_pos u).le,
    Real.norm_of_nonneg (rayScale_pos _ hx u).le,rayScale_eq _ hu]

theorem properDensity_mass {x t : ℝ} (hx : 0 < x) (ht : x ≤ t) :
    IntegrableOn (d.properDensity x) (Ioi t) ∧
    (∫ u in Ioi t, ‖d.properDensity x u‖) =
      1/(3*(scaledGenerator k d.hk.le n).distance t^3) := by
  obtain ⟨hi,hm⟩ := fixed_distance_density_integral d.hk n (hx.trans_le ht) 3 (by decide)
  have he : (fun u => ‖d.properDensity x u‖) =ᵐ[volume.restrict (Ioi t)]
      fun u => (scaledGenerator k d.hk.le n).D u/(scaledGenerator k d.hk.le n).distance u^4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact d.properDensity_norm hx (ht.trans (show t < u from hu).le)
  refine ⟨hi.mono' (d.properDensity_meas x).aestronglyMeasurable (he.mono fun u hu => hu.le),?_⟩
  rw [integral_congr_ae he,hm]
  norm_num

theorem properSource_meas (x : ℝ) (v : ℝ → ℂ) (hv : StronglyMeasurable v) :
    StronglyMeasurable (d.properSource x v) :=
  ((Complex.continuous_ofReal.comp (rayScale_cont _ x)).pow 3).stronglyMeasurable.mul
    (applyKernel_meas _ _ _ _ d.causalPhase_meas (d.properDensity_meas x) hv)

theorem properSource_bound {x : ℝ} (hx : 0 < x) (v : ℝ → ℂ) (hv : StronglyMeasurable v)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u ≥ x, ‖v u‖ ≤ C) (t : ℝ) (ht : x ≤ t) :
    ‖d.properSource x v t‖ ≤ C/3 := by
  let g := scaledGenerator k d.hk.le n
  have hp : 0 < g.distance t := (hx.trans_le ht).trans_le (g.distance_ge (hx.le.trans ht))
  have hi := d.properDensity_mass hx ht
  have hb' : ∀ᵐ u ∂volume.restrict (Ioi t), ‖v u‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hb u (ht.trans (show t < u from hu).le)
  have h := applyKernel_bound (volume.restrict (Ioi t)) d.causalPhase (d.properDensity x) v
    d.causalPhase_meas d.causalPhase_norm hi.1 hv hC hb' t
  rw [hi.2] at h
  have he : applyKernel (volume.restrict (Ioi x)) d.causalPhase (d.properDensity x) v t =
      applyKernel (volume.restrict (Ioi t)) d.causalPhase (d.properDensity x) v t := by
    rw [d.causalPhase_apply_restrict ht,d.causalPhase_apply_restrict le_rfl]
  unfold properSource
  dsimp only
  rw [he,norm_mul,norm_pow,Complex.norm_real,rayScale_eq _ ht,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  change g.distance t^3*(C*(1/(3*g.distance t^3)))=C/3
  field_simp [hp.ne'] <;> ring

theorem properSource_sub {x : ℝ} (hx : 0 < x) (v v' : ℝ → ℂ)
    (hv : Admissible (Ici x) v) (hv' : Admissible (Ici x) v') (t : ℝ) :
    d.properSource x v t-d.properSource x v' t = d.properSource x (fun u => v u-v' u) t := by
  obtain ⟨hv,C,hC,hb⟩ := hv
  obtain ⟨hv',C',hC',hb'⟩ := hv'
  have hs : ∀ᵐ u ∂volume.restrict (Ioi x), u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  unfold properSource
  rw [← mul_sub,applyKernel_sub _ _ _ _ _ d.causalPhase_meas d.causalPhase_norm
    (d.properDensity_mass hx le_rfl).1 hv hv' hC hC' (hs.mono hb) (hs.mono hb')]

theorem properSource_difference {x : ℝ} (hx : 0 < x) (v v' : ℝ → ℂ)
    (hv : Admissible (Ici x) v) (hv' : Admissible (Ici x) v') {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ u ≥ x, ‖v u-v' u‖ ≤ ε) (t : ℝ) (ht : x ≤ t) :
    ‖d.properSource x v t-d.properSource x v' t‖ ≤ ε/3 := by
  rw [d.properSource_sub hx v v' hv hv']
  exact d.properSource_bound hx _ (hv.1.sub hv'.1) hε he t ht

def normalizedPotential (x u : ℝ) : ℂ :=
  let g := scaledGenerator k d.hk.le n
  (rayScale g x u:ℂ)^4 * P k n c (shifted 0 (max x u))

theorem normalizedPotential_eq {x u : ℝ} (hu : x ≤ u) :
    d.normalizedPotential x u = ((scaledGenerator k d.hk.le n).distance u:ℂ)^4*P k n c (shifted 0 u) := by
  simp [normalizedPotential,rayScale_eq _ hu,max_eq_right hu]

theorem normalizedPotential_meas {x : ℝ} (hd : d.R ≤ x) : StronglyMeasurable (d.normalizedPotential x) := by
  -- The clamped potential agrees globally with the continuous ray weight
  -- divided by its nonvanishing real Jacobian.
  let g := scaledGenerator k d.hk.le n
  have he : d.normalizedPotential x = fun u =>
    (rayScale g x u:ℂ)^4 * (d.weight (max x u)/(g.D (max x u):ℂ)) := by
    funext u
    have hu : d.R ≤ max x u := hd.trans (le_max_left _ _)
    have hp : 0 < max x u := d.Rpos.trans_le hu
    have hj := Jplus_real k d.hk.le n hp (by simpa [shifted] using d.ray_outer hu)
    have hn : (g.D (max x u):ℂ) ≠ 0 := by exact_mod_cast (g.D_pos (max x u)).ne'
    rw [d.weight_exact hu,show shifted 0 (max x u) = ((max x u : ℝ):ℂ) by simp [shifted],hj]
    unfold normalizedPotential
    rw [show shifted 0 (max x u) = ((max x u : ℝ):ℂ) by simp [shifted],mul_div_cancel_right₀ _ hn]
  rw [he]
  exact ((Complex.continuous_ofReal.comp (rayScale_cont _ x)).pow 4).stronglyMeasurable.mul
    (((d.weight_cont.comp (continuous_const.max continuous_id)).measurable.div
      (Complex.continuous_ofReal.comp (g.D_cont.comp (continuous_const.max continuous_id))).measurable).stronglyMeasurable)

theorem properSource_actual {x : ℝ} (hx : 0 < x) (hd : d.R ≤ x) (t : ℝ) :
    d.properSource x (d.normalizedPotential x) t =
      d.riccatiBase x (rayScale (scaledGenerator k d.hk.le n) x) t := by
  let g := scaledGenerator k d.hk.le n
  unfold properSource riccatiBase applyKernel
  dsimp only
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : x ≤ u := (show x < u from hu).le
  have hp := hx.trans_le hu'
  have hj := Jplus_real k d.hk.le n hp (by simpa [shifted] using d.ray_outer (hd.trans hu'))
  have hD : (g.distance u:ℂ) ≠ 0 := by exact_mod_cast (hp.trans_le (g.distance_ge hp.le)).ne'
  rw [d.normalizedPotential_eq hu',d.weight_exact (hd.trans hu'),mul_one]
  unfold properDensity
  dsimp only
  rw [rayScale_eq _ hu',show shifted 0 u = (u:ℂ) by simp [shifted],hj]
  have hD' : ((scaledGenerator k d.hk.le n).distance u:ℂ) ≠ 0 := hD
  field_simp [hD']
  <;> ring

end M15.Normalized.ComplexGeometry.RayData
