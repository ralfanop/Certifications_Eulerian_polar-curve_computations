import M15_V607E_ActualRiccatiIteration
import M15_V607E_FixedRayJost
import M15_V607E_MixedQuadraticFamily

noncomputable section
set_option maxHeartbeats 300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraRemainder

/-- Positive clamping of the genuine proper distance, for global
measurability of the normalized Riccati kernel. -/
def rayScale (g : M15.Normalized.Generator) (x t : ℝ) : ℝ := g.distance (max x t)

theorem rayScale_pos (g : M15.Normalized.Generator) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 < rayScale g x t := (hx.trans_le (le_max_left _ _)).trans_le
      (g.distance_ge (hx.le.trans (le_max_left _ _)))

theorem rayScale_cont (g : M15.Normalized.Generator) (x : ℝ) : Continuous (rayScale g x) :=
  g.distance_cont.comp (continuous_const.max continuous_id)

theorem rayScale_mono (g : M15.Normalized.Generator) (x : ℝ) : Monotone (rayScale g x) :=
  fun _ _ h => g.distance_strictMono.monotone (max_le_max_left x h)

theorem rayScale_eq (g : M15.Normalized.Generator) {x t : ℝ} (ht : x ≤ t) :
    rayScale g x t=g.distance t := by simp [rayScale,max_eq_right ht]

namespace RayData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

theorem modTail_le_mass {t : ℝ} (ht : d.R ≤ t) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ u ≥ t, ‖d.normalizedJost u‖ ≤ B) :
    ‖d.modTail t‖ ≤ B*d.physicalMass t := by
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr d.nonzero
  have hs : ∀ᵐ u ∂volume.restrict (Ioi t), ‖d.normalizedJost u‖ ≤ B :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu => hb _ hu.le
  have h := applyKernel_bound (volume.restrict (Ioi t)) d.momentumKernel
    (fun u => d.weight u/q) d.normalizedJost d.momentumKernel_cont.stronglyMeasurable
    d.momentumKernel_bound (d.actualWeight_integrable ht) d.normalizedJost_meas hB hs t
  rw [← d.momentum_exact ht,actualWeight_mass,norm_div] at h
  exact (div_le_iff₀ hq).mp h |>.trans_eq (by field_simp [hq.ne'])

theorem riccatiBase_le_mass {x t : ℝ} (hx : d.R ≤ x) (ht : x ≤ t)
    (rho : ℝ → ℝ) (hpos : 0 ≤ rho t) :
    ‖d.riccatiBase x rho t‖ ≤ (rho t)^3*d.physicalMass t := by
  have hwi : Integrable d.weight (volume.restrict (Ioi t)) :=
    (d.physicalMass_integrable.mono_set (Ioi_subset_Ioi (hx.trans ht))).mono'
      d.weight_cont.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have h := applyKernel_bound (volume.restrict (Ioi t)) d.causalPhase d.weight (fun _ => 1)
    d.causalPhase_meas d.causalPhase_norm hwi stronglyMeasurable_const (E:=1) (by norm_num) (by simp) t
  rw [one_mul] at h
  have he : applyKernel (volume.restrict (Ioi x)) d.causalPhase d.weight (fun _ => 1) t =
      applyKernel (volume.restrict (Ioi t)) d.causalPhase d.weight (fun _ => 1) t := by
    rw [d.causalPhase_apply_restrict ht,d.causalPhase_apply_restrict le_rfl]
  rw [riccatiBase,he,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hpos _)

theorem riccatiWeight_fixed_bound {x : ℝ} (hx : 0 < x) (hd : d.R ≤ x)
    (hj : ∀ t ≥ x, ‖Jplus k n (shifted y t)‖ ≤ 2*(scaledGenerator k d.hk.le n).D t) :
    IntegrableOn (d.riccatiWeight (rayScale (scaledGenerator k d.hk.le n) x)) (Ioi x) ∧
    (∫ u in Ioi x, ‖d.riccatiWeight (rayScale (scaledGenerator k d.hk.le n) x) u‖) ≤
      1/(scaledGenerator k d.hk.le n).distance x^2 := by
  let g := scaledGenerator k d.hk.le n
  let rho := rayScale g x
  have hi : IntegrableOn (fun t => g.D t/g.distance t^3) (Ioi x) ∧
      (∫ t in Ioi x, g.D t/g.distance t^3)=1/(2*g.distance x^2) := by
    simpa only [Nat.cast_ofNat] using fixed_distance_density_integral d.hk n hx 2 (by decide)
  have hmajor : IntegrableOn (fun t => 2*(g.D t/g.distance t^3)) (Ioi x) := hi.1.const_mul 2
  have hb : ∀ᵐ t ∂volume.restrict (Ioi x), ‖d.riccatiWeight rho t‖ ≤ 2*(g.D t/g.distance t^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [riccatiWeight,norm_div,norm_neg,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (rayScale_pos g hx t).le,rayScale_eq g ht.le,
      jac,rayJac,max_eq_right (hd.trans ht.le)]
    have hD : 0 < g.distance t := (hx.trans_le ht.le).trans_le (g.distance_ge (hx.le.trans ht.le))
    have hbd : ‖Jplus k n (shifted y t)‖ ≤ 2*g.D t := hj t ht.le
    calc
      _ ≤ (2*g.D t)/g.distance t^3 := div_le_div_of_nonneg_right hbd (pow_nonneg hD.le 3)
      _ = _ := by ring
  have hwi : IntegrableOn (d.riccatiWeight rho) (Ioi x) :=
    hmajor.mono' (d.riccatiWeight_meas rho (rayScale_cont g x)).aestronglyMeasurable hb
  refine ⟨hwi,?_⟩
  calc
    _ ≤ ∫ u in Ioi x, 2*(g.D u/g.distance u^3) := integral_mono_ae hwi.norm hmajor hb
    _ = _ := by
      rw [integral_const_mul]
      rw [hi.2]
      ring

end RayData

/-- All-order nonlinear Riccati-Volterra approximation on the actual
moving cutoff, for each fixed complex ray. The error constants are
independent of N and frequency; only the geometric ray is fixed. -/
theorem fixed_ray_nonlinear_all_orders {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ T M : ℝ, 0 < T ∧ 0 < M ∧ ∀ x ≥ T,
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R < x →
      ∀ N : ℕ, ∀ t ≥ x,
      ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t -
        quadraticPicard (volume.restrict (Ioi x)) (d.riccatiKernel (rayScale (scaledGenerator k hk.le n) x))
          (d.riccatiWeight (rayScale (scaledGenerator k hk.le n) x))
          (d.riccatiBase x (rayScale (scaledGenerator k hk.le n) x)) N t‖ ≤
        (M^2/(scaledGenerator k hk.le n).distance x^2)*
          (2*M/(scaledGenerator k hk.le n).distance x^2)^N := by
  obtain ⟨R,C,hR,hC,hm⟩ := fixed_ray_physicalMass hk hn c y
  obtain ⟨S,hS,hj⟩ := fixed_ray_J_upper hk hn y
  let g := scaledGenerator k hk.le n
  let T := max (max R S) (8*C+2)
  let M := 4*C
  refine ⟨T,M,hR.trans_le ((le_max_left R S).trans (le_max_left _ _)),by positivity,
    fun x hx d hd N t ht => ?_⟩
  let rho := rayScale g x
  have hxR := (le_max_left R S).trans ((le_max_left _ _).trans hx)
  have hxS := (le_max_right R S).trans ((le_max_left _ _).trans hx)
  have hxC := (le_max_right (max R S) (8*C+2)).trans hx
  have hx0 := hR.trans_le hxR
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  have hnorm : ‖I/(g.distance x:ℂ)‖ = 1/g.distance x := by
    rw [norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hmass : d.physicalMass x/‖I/(g.distance x:ℂ)‖ ≤ C/g.distance x^2 := by
    rw [hnorm]
    apply (div_le_iff₀ (by positivity)).mpr
    have he : C/g.distance x^2*(1/g.distance x)= C/g.distance x^3 := by field_simp [hp.ne'] <;> ring <;> simp
    rw [he]
    exact hm x hxR d hd.le
  have hquarter : d.physicalMass x/‖I/(g.distance x:ℂ)‖ ≤ 1/4 := by
    apply hmass.trans
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := g.distance_ge hx0.le
    nlinarith [sq_nonneg (g.distance x-1)]
  have hsmall : d.physicalMass x/‖I/(g.distance x:ℂ)‖ ≤ 1/2 := hquarter.trans (by norm_num)
  have hdev (u : ℝ) (hu : x ≤ u) : ‖d.normalizedJost u-1‖ ≤ 1/2 := by
    have h := d.actualPicard_error hd.le hsmall 0 u hu
    change ‖d.normalizedJost u-1‖ ≤ 2*(d.physicalMass x/‖I/(g.distance x:ℂ)‖)^1 at h
    rw [pow_one] at h
    linarith
  have hF (u : ℝ) (hu : x ≤ u) : 1/2 ≤ ‖d.normalizedJost u‖ ∧ ‖d.normalizedJost u‖ ≤ 2 := by
    have h₁ := norm_sub_norm_le (1:ℂ) (d.normalizedJost u)
    rw [norm_one,norm_sub_rev] at h₁
    have h₂ := norm_sub_norm_le (d.normalizedJost u) (1:ℂ)
    rw [norm_one] at h₂
    constructor <;> linarith [hdev u hu]
  have hzero : ∀ u ≥ x, d.normalizedJost u ≠ 0 :=
    fun u hu => norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hF u hu).1)
  have hb (u : ℝ) (hu : x ≤ u) : ‖d.scaledRiccati rho u‖ ≤ M := by
    have hdu : 0 < g.distance u := (hx0.trans_le hu).trans_le (g.distance_ge (hx0.le.trans hu))
    have hmod := (d.modTail_le_mass (hd.le.trans hu) 2 (by norm_num)
      (fun v hv => (hF v (hu.trans hv)).2)).trans
      (mul_le_mul_of_nonneg_left (hm u (hxR.trans hu) d (hd.le.trans hu)) (by norm_num))
    rw [scaledRiccati,riccati,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg
      (rayScale_pos g hx0 u).le,rayScale_eq g hu,norm_div]
    have hbound : ‖d.modTail u‖ / ‖d.normalizedJost u‖ ≤ (2*(C/g.distance u^3))/(1/2) :=
      (div_le_div_of_nonneg_right hmod (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (hF u hu).1)
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by
      unfold M; field_simp [hdu.ne']; ring)
  have hbase (u : ℝ) (hu : x ≤ u) : ‖d.riccatiBase x rho u‖ ≤ M/2 := by
    have hdu : 0 < g.distance u := (hx0.trans_le hu).trans_le (g.distance_ge (hx0.le.trans hu))
    have h := d.riccatiBase_le_mass hd.le hu rho (rayScale_pos g hx0 u).le
    change ‖d.riccatiBase x rho u‖ ≤ (rayScale g x u)^3*d.physicalMass u at h
    rw [rayScale_eq g hu] at h
    calc
      _ ≤ g.distance u^3*(C/g.distance u^3) := h.trans (mul_le_mul_of_nonneg_left
        (hm u (hxR.trans hu) d (hd.le.trans hu)) (by positivity))
      _ = C := by field_simp [hdu.ne']
      _ ≤ M/2 := by unfold M; linarith
  have hw := d.riccatiWeight_fixed_bound hx0 hd.le (fun u hu => hj u (hxS.trans hu))
  have hA : 0 ≤ 1/g.distance x^2 := by positivity
  have hcontract : (1/g.distance x^2)*M ≤ 1/2 := by
    rw [show (1/g.distance x^2)*M=M/g.distance x^2 by ring]
    apply (div_le_iff₀ (by positivity)).mpr
    unfold M
    have hh := g.distance_ge hx0.le
    nlinarith [sq_nonneg (g.distance x-1)]
  have he := d.scaledRiccati_picard_error hd hzero rho (rayScale_cont g x)
    (rayScale_pos g hx0) (rayScale_mono g x) hw.1 (R:=M) (A:=1/g.distance x^2)
    (by positivity) hA hcontract hw.2 hb hbase N t ht
  exact he.trans_eq (by ring)

/-- Exact mixed-scale error of the genuinely nonlinear solution
at the moving proper distance exp(ell)=1/r, on each fixed sheet ray. -/
theorem fixed_ray_nonlinear_mixed {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) (ps : List ℕ) (N : ℕ) (m : ℝ) (hN : m < 2*((N:ℝ)+1))
    (d : ∀ ell : ℝ, RayData k n c y
      (I/(((scaledGenerator k hk.le n).distance ((scaledGenerator k hk.le n).U (Real.exp ell))):ℂ)))
    (h : ∀ᶠ ell : ℝ in atTop, (d ell).R < (scaledGenerator k hk.le n).U (Real.exp ell)) :
    Tendsto (fun ell : ℝ =>
      let g := scaledGenerator k hk.le n
      let x := g.U (Real.exp ell)
      let rho := rayScale g x
      Real.exp (m*ell)*logarithmicWeight ps ell*
        ‖(d ell).scaledRiccati rho x-
          quadraticPicard (volume.restrict (Ioi x)) ((d ell).riccatiKernel rho)
            ((d ell).riccatiWeight rho) ((d ell).riccatiBase x rho) N x‖)
        atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨T,M,hT,hM,hm⟩ := fixed_ray_nonlinear_all_orders hk hn c y
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  change Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*
    ‖(d ell).scaledRiccati (rayScale g (g.U (Real.exp ell))) (g.U (Real.exp ell))-
      quadraticPicard (volume.restrict (Ioi (g.U (Real.exp ell))))
        ((d ell).riccatiKernel (rayScale g (g.U (Real.exp ell))))
        ((d ell).riccatiWeight (rayScale g (g.U (Real.exp ell))))
        ((d ell).riccatiBase (g.U (Real.exp ell)) (rayScale g (g.U (Real.exp ell)))) N
        (g.U (Real.exp ell))‖) atTop (𝓝 0)
  apply mixed_error_of_radial_bound ps _ (C:=M^2*(2*M)^N) (by positivity) hN
  filter_upwards [h,hU.eventually (eventually_ge_atTop T)] with ell hd hx
  rw [abs_of_nonneg (norm_nonneg _)]
  have hb := hm (g.U (Real.exp ell)) hx (d ell) hd N (g.U (Real.exp ell)) le_rfl
  refine hb.trans_eq ?_
  rw [g.distance_U,← Real.exp_nat_mul]
  norm_num
  have he : (Real.exp (2*ell))⁻¹=Real.exp (-2*ell) := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [div_eq_mul_inv,div_eq_mul_inv,he,mul_pow,← Real.exp_nat_mul]
  rw [show -(2*((N:ℝ)+1)*ell)=(-2*ell)+(N:ℝ)*(-2*ell) by ring,Real.exp_add]
  ring

end M15.Normalized.ComplexGeometry
