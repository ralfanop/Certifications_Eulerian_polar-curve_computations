import M15_V607F_PolynomialRemainder
import M15_V607E_FixedRayNonlinear

/-! The stabilized radial coefficient recursion on the actual moving
Eulerian ray, with frequency held in the coefficient functions. The
explicit radial factor is z=D(x)^(-2); the remaining weight has mass
at most one. -/
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

namespace RayData
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

def radialWeight (x : ℝ) (u : ℝ) : ℂ :=
  ((scaledGenerator k d.hk.le n).distance x:ℂ)^2*d.riccatiWeight (rayScale (scaledGenerator k d.hk.le n) x) u

def radialProfileCoefficient (x : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  radialCoefficient (volume.restrict (Ioi x)) (d.riccatiKernel (rayScale (scaledGenerator k d.hk.le n) x))
    (d.radialWeight x) (d.riccatiBase x (rayScale (scaledGenerator k d.hk.le n) x)) j t

def radialProfileTruncation (x : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (N+1), d.radialProfileCoefficient x j t *
    (((scaledGenerator k d.hk.le n).distance x:ℂ)^2)⁻¹^j

theorem radialProfileCoefficient_zero (x t : ℝ) :
    d.radialProfileCoefficient x 0 t = d.riccatiBase x (rayScale (scaledGenerator k d.hk.le n) x) t :=
  radialCoefficient_zero _ _ _ _ _

theorem radialProfileCoefficient_succ (x t : ℝ) (j : ℕ) :
    d.radialProfileCoefficient x (j+1) t =
      applyKernel (volume.restrict (Ioi x)) (d.riccatiKernel (rayScale (scaledGenerator k d.hk.le n) x))
        (d.radialWeight x) (fun u => ∑ ij ∈ Finset.antidiagonal j,
          d.radialProfileCoefficient x ij.1 u*d.radialProfileCoefficient x ij.2 u) t :=
  radialCoefficient_succ _ _ _ _ j t

theorem radialWeight_mass {x : ℝ} (hx : 0 < x) (hd : d.R ≤ x)
    (hj : ∀ t ≥ x, ‖Jplus k n (shifted y t)‖ ≤ 2*(scaledGenerator k d.hk.le n).D t) :
    IntegrableOn (d.radialWeight x) (Ioi x) ∧
      (∫ u in Ioi x, ‖d.radialWeight x u‖) ≤ 1 := by
  let g := scaledGenerator k d.hk.le n
  have hp : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  obtain ⟨hi,hm⟩ := d.riccatiWeight_fixed_bound hx hd hj
  refine ⟨hi.const_mul ((g.distance x:ℂ)^2),?_⟩
  have hp' : 0 ≤ (scaledGenerator k d.hk.le n).distance x := hp.le
  simp only [radialWeight,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp',integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by
    change g.distance x^2*(1/g.distance x^2)=1
    field_simp [hp.ne'])

theorem radialWeight_meas (x : ℝ) : StronglyMeasurable (d.radialWeight x) :=
  stronglyMeasurable_const.mul (d.riccatiWeight_meas _ (rayScale_cont _ x))

theorem radialWeight_scale {x : ℝ} (hx : 0 < x) :
    (fun u => (((scaledGenerator k d.hk.le n).distance x:ℂ)^2)⁻¹*d.radialWeight x u) =
      d.riccatiWeight (rayScale (scaledGenerator k d.hk.le n) x) := by
  let g := scaledGenerator k d.hk.le n
  have hp : 0 < g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hc : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  funext u; unfold radialWeight
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hc),one_mul]

end RayData

/-- Explicit finite radial polynomial at arbitrary order on the genuine
outgoing ray. Both the stable coefficient family and the error bound are
uniform in the moving cutoff and t≥x (for fixed geometry and ray). -/
theorem fixed_ray_radial_coefficients {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∃ E : ℕ → ℝ, (∀ N, 0 ≤ E N) ∧
      ∀ x ≥ T, ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R < x →
        ∀ N : ℕ, ∀ t ≥ x,
          ‖d.radialProfileCoefficient x N t‖ ≤ polynomialBound 1 C N ∧
          ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t-d.radialProfileTruncation x N t‖ ≤
            E N*((1/(scaledGenerator k hk.le n).distance x^2)^(N+1)) := by
  obtain ⟨T,M,hT,hM,hactual⟩ := fixed_ray_nonlinear_all_orders hk hn c y
  obtain ⟨R,C,hR,hC,hm⟩ := fixed_ray_physicalMass hk hn c y
  obtain ⟨S,hS,hj⟩ := fixed_ray_J_upper hk hn y
  let g := scaledGenerator k hk.le n
  let L := max (max (max T R) S) 2
  let E := fun N : ℕ => M^2*(2*M)^N+((picardDegree N-N:ℕ):ℝ)*polynomialBound 1 C N
  refine ⟨L,C,by positivity,hC,E,fun N => ?_,fun x hx d hd N t ht => ?_⟩
  · unfold E
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (polynomialBound_nonneg zero_le_one hC.le N))
  have hxT := (le_max_left T R).trans ((le_max_left _ S).trans ((le_max_left _ _).trans hx))
  have hxR := (le_max_right T R).trans ((le_max_left _ S).trans ((le_max_left _ _).trans hx))
  have hxS := (le_max_right (max T R) S).trans ((le_max_left _ _).trans hx)
  have hx2 := (le_max_right (max (max T R) S) 2).trans hx
  have hx0 : 0 < x := by linarith
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  let rho := rayScale g x
  let μ := volume.restrict (Ioi x)
  let K := d.riccatiKernel rho
  let w := d.radialWeight x
  let b := d.riccatiBase x rho
  let z : ℂ := ((g.distance x:ℂ)^2)⁻¹
  have hz : ‖z‖=1/g.distance x^2 := by
    rw [show z=((g.distance x:ℂ)^2)⁻¹ from rfl,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,one_div]
  have hzle : ‖z‖ ≤ 1 := by rw [hz]; apply (div_le_one (by positivity)).mpr; nlinarith [g.distance_ge hx0.le]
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
  refine ⟨radialCoefficient_bound μ K w b (Ici x) hK hk' hw hwi hs hb zero_le_one hC.le hmass hbase N t ht,?_⟩
  have hscale : (fun u => z*w u) = d.riccatiWeight rho := d.radialWeight_scale hx0
  have hactual' := hactual x hxT d hd N t ht
  have hpoly := polynomialPicard_truncation μ K w b N z t _ (polynomialBound_nonneg zero_le_one hC.le N) hzle
    (fun j => polynomialPicard_coeff_bound μ K w b (Ici x) hK hk' hw hwi hs hb zero_le_one hC.le hmass hbase N j t ht)
  rw [polynomialPicard_eval μ K w b (Ici x) hK hk' hw hwi hs ⟨hb,C,hC.le,hbase⟩,hscale] at hpoly
  change ‖quadraticPicard μ K (d.riccatiWeight rho) b N t-d.radialProfileTruncation x N t‖ ≤ _ at hpoly
  change ‖d.scaledRiccati rho t-quadraticPicard μ K (d.riccatiWeight rho) b N t‖ ≤ _ at hactual'
  calc
    _ ≤ ‖d.scaledRiccati rho t-quadraticPicard μ K (d.riccatiWeight rho) b N t‖+
        ‖quadraticPicard μ K (d.riccatiWeight rho) b N t-d.radialProfileTruncation x N t‖ := by
      change ‖d.scaledRiccati rho t-d.radialProfileTruncation x N t‖ ≤ _
      rw [show d.scaledRiccati rho t-d.radialProfileTruncation x N t =
        (d.scaledRiccati rho t-quadraticPicard μ K (d.riccatiWeight rho) b N t)+
        (quadraticPicard μ K (d.riccatiWeight rho) b N t-d.radialProfileTruncation x N t) by ring]
      exact norm_add_le _ _
    _ ≤ _ := (add_le_add hactual' hpoly).trans_eq (by
      change M^2/g.distance x^2*(2*M/g.distance x^2)^N+_ = _
      rw [hz]
      unfold E
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_pow,pow_succ,one_div]
      ring)

end M15.Normalized.ComplexGeometry
