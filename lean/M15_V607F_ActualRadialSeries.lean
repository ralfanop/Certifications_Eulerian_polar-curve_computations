import M15_V607F_ActualRadialCoefficients
import M15_V607F_RadialSeries

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

/-- The actual nonlinear solution on a fixed outgoing ray equals the
absolutely convergent radial-profile series for sufficiently small r.
The kernel and the coefficient profiles are frozen at the given x and q. -/
theorem fixed_ray_radial_series {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (y : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ x ≥ T, ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)),
      d.R < x → ∀ t ≥ x,
        HasSum (fun j : ℕ => d.radialProfileCoefficient x j t*
          (((scaledGenerator k hk.le n).distance x:ℂ)^2)⁻¹^j)
          (d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t) ∧
        Summable (fun j : ℕ => ‖d.radialProfileCoefficient x j t*
          (((scaledGenerator k hk.le n).distance x:ℂ)^2)⁻¹^j‖) := by
  obtain ⟨T,M,hT,hM,hactual⟩ := fixed_ray_nonlinear_all_orders hk hn c y
  obtain ⟨R,C,hR,hC,hm⟩ := fixed_ray_physicalMass hk hn c y
  obtain ⟨S,hS,hj⟩ := fixed_ray_J_upper hk hn y
  let g := scaledGenerator k hk.le n
  let L := max (max (max T R) S) (8*(C+M)+2)
  refine ⟨L,by unfold L; positivity,fun x hx d hd t ht => ?_⟩
  have hxT := (le_max_left T R).trans ((le_max_left _ S).trans ((le_max_left _ _).trans hx))
  have hxR := (le_max_right T R).trans ((le_max_left _ S).trans ((le_max_left _ _).trans hx))
  have hxS := (le_max_right (max T R) S).trans ((le_max_left _ _).trans hx)
  have hxB := (le_max_right (max (max T R) S) (8*(C+M)+2)).trans hx
  have hx0 : 0 < x := by linarith
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  have hbig : 4*C < g.distance x^2 ∧ 2*M < g.distance x^2 := by
    have h := g.distance_ge hx0.le
    have hh : 2 ≤ g.distance x := by linarith
    constructor <;> nlinarith [mul_nonneg (show 0 ≤ g.distance x-1 by linarith) hp.le]
  let rho := rayScale g x
  let μ := volume.restrict (Ioi x)
  let K := d.riccatiKernel rho
  let w := d.radialWeight x
  let b := d.riccatiBase x rho
  let z : ℂ := ((g.distance x:ℂ)^2)⁻¹
  have hz : ‖z‖=1/g.distance x^2 := by
    rw [show z=((g.distance x:ℂ)^2)⁻¹ from rfl,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,one_div]
  have hcontract : 4*1*C*‖z‖<1 := by
    rw [hz]
    rw [mul_one,mul_one_div]
    exact (div_lt_one (by positivity)).mpr hbig.1
  have hK := d.riccatiKernel_meas rho (rayScale_cont g x)
  have hk' := d.riccatiKernel_norm rho (rayScale_pos g hx0) (rayScale_mono g x)
  have hw := d.radialWeight_meas x
  obtain ⟨hwi,hmass⟩ := d.radialWeight_mass hx0 hd.le (fun u hu => hj u (hxS.trans hu))
  have hs : ∀ᵐ u ∂μ, u ∈ Ici x := (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  have hb := d.riccatiBase_meas x rho (rayScale_cont g x)
  have hbase : ∀ u ∈ Ici x, ‖b u‖ ≤ C := by
    intro u hu
    have hu0 : 0 < u := hx0.trans_le hu
    have hdu : 0 < g.distance u := hu0.trans_le (g.distance_ge hu0.le)
    have h := d.riccatiBase_le_mass hd.le hu rho (rayScale_pos g hx0 u).le
    change ‖b u‖ ≤ (rayScale g x u)^3*d.physicalMass u at h
    rw [rayScale_eq g hu] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hm u (hxR.trans hu) d (hd.le.trans hu)) (by positivity))).trans_eq
      (by change g.distance u^3*(C/g.distance u^3)=C; field_simp [hdu.ne'])
  have hscale : (fun u => z*w u) = d.riccatiWeight rho := d.radialWeight_scale hx0
  have hv : Tendsto (fun N : ℕ => quadraticPicard μ K (fun u => z*w u) b N t) atTop
      (𝓝 (d.scaledRiccati rho t)) := by
    rw [hscale]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hr : 0 ≤ 2*M/g.distance x^2 := by positivity
    have hr' : 2*M/g.distance x^2 < 1 := (div_lt_one (by positivity)).mpr hbig.2
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (M^2/g.distance x^2)
    simp only [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    exact Eventually.of_forall fun N => by
      rw [norm_sub_rev]
      exact hactual x hxT d hd N t ht
  exact ⟨radialSeries_eq_picard_limit μ K w b (Ici x) hK hk' hw hwi hs hb zero_le_one hC.le hmass hbase
      z hcontract t ht _ hv,
    radialCoefficient_summable_norm μ K w b (Ici x) hK hk' hw hwi hs hb zero_le_one hC.le hmass hbase z hcontract t ht⟩

end M15.Normalized.ComplexGeometry
