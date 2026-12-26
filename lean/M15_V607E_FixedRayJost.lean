import M15_V607E_ActualVolterraMomentum
import M15_V607E_FixedRayMass

noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraRemainder

/-- A physical-mass bound on each fixed complex ray, independent of
frequency and of the auxiliary cutoff used in RayData. -/
theorem fixed_ray_physicalMass {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ t ≥ R, ∀ {q : ℂ} (d : RayData k n c y q), d.R ≤ t →
      d.physicalMass t ≤ C/(scaledGenerator k hk.le n).distance t^3 := by
  obtain ⟨R,C,hR,hC,hb⟩ := fixed_ray_weight_decay hk hn c y
  let g := scaledGenerator k hk.le n
  refine ⟨R,C,hR,hC,fun t ht q d hd => ?_⟩
  have hi := fixed_distance_density_integral hk n (hR.trans_le ht) 3 (by decide)
  have hi' := (hi.1.const_mul C)
  unfold RayData.physicalMass
  calc
    _ ≤ ∫ u in Ioi t, C*(g.D u/g.distance u^4) := by
      apply integral_mono_ae (d.physicalMass_integrable.mono_set (Ioi_subset_Ioi hd)) hi'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [d.weight_exact (hd.trans hu.le),← mul_div_assoc]
      exact hb u (ht.trans hu.le)
    _ = C*(1/(3*g.distance t^3)) := by rw [integral_const_mul,hi.2]; norm_num [g]
    _ ≤ C/g.distance t^3 := by
      have hD : 0 < g.distance t := (hR.trans_le ht).trans_le (g.distance_ge (hR.trans_le ht).le)
      rw [show C*(1/(3*g.distance t^3))=(C/3)/g.distance t^3 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Concrete radial matching-point mass, with constants depending
only on the fixed ray and geometry, not on the frequency. -/
theorem fixed_ray_mass_small {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R,
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
      d.physicalMass x/‖I/((scaledGenerator k hk.le n).distance x:ℂ)‖ ≤ 1/4 ∧
      d.physicalMass x/‖I/((scaledGenerator k hk.le n).distance x:ℂ)‖ ≤ C/(scaledGenerator k hk.le n).distance x^2 := by
  obtain ⟨R,C,hR,hC,hm⟩ := fixed_ray_physicalMass hk hn c y
  let g := scaledGenerator k hk.le n
  refine ⟨max R (8*C+2),C,hR.trans_le (le_max_left _ _),hC,fun x hx d hd => ?_⟩
  have hxR := (le_max_left R _).trans hx
  have hxC := (le_max_right R (8*C+2)).trans hx
  have hx0 : 0 < x := hR.trans_le hxR
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  have hnorm : ‖I/(g.distance x:ℂ)‖ = 1/g.distance x := by
    rw [norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hmass : d.physicalMass x/‖I/(g.distance x:ℂ)‖ ≤ C/g.distance x^2 := by
    rw [hnorm]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show C/g.distance x^2*(1/g.distance x)=C/g.distance x^3 by
      field_simp [hp.ne'] <;> ring <;> simp]
    exact hm x hxR d hd
  refine ⟨hmass.trans ?_,hmass⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := g.distance_ge hx0.le
  nlinarith [sq_nonneg (g.distance x-1)]

theorem fixed_ray_jost_all_orders {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R,
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
      ∀ N : ℕ, (∀ t ≥ x, ‖d.normalizedJost t-d.actualPicard x N t‖ ≤
        2*(C/(scaledGenerator k hk.le n).distance x^2)^(N+1)) ∧
      ‖d.modTail x/(I/((scaledGenerator k hk.le n).distance x:ℂ))-d.momentumPicard x N‖ ≤
        2*(C/(scaledGenerator k hk.le n).distance x^2)^(N+2) := by
  obtain ⟨R,C,hR,hC,h⟩ := fixed_ray_mass_small hk hn c y
  refine ⟨R,C,hR,hC,fun x hx d hd N => ?_⟩
  obtain ⟨hquarter,hq⟩ := h x hx d hd
  have hsmall := hquarter.trans (by norm_num : (1/4:ℝ)≤1/2)
  have hA := div_nonneg (d.physicalMass_nonneg x) (norm_nonneg (I/((scaledGenerator k hk.le n).distance x:ℂ)))
  exact ⟨fun t ht => (d.actualPicard_error hd hsmall N t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hq _) (by norm_num)),
    (d.momentumPicard_error hd hsmall N).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hq _) (by norm_num))⟩

theorem fixed_ray_jost_mixed {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) (ps : List ℕ) (t : ℝ → ℝ) (N : ℕ) (m : ℝ) (hN : m < 2*((N:ℝ)+1))
    (d : ∀ ell : ℝ, RayData k n c y
      (I/(((scaledGenerator k hk.le n).distance ((scaledGenerator k hk.le n).U (Real.exp ell))):ℂ)))
    (h : ∀ᶠ ell : ℝ in atTop,
      (d ell).R ≤ (scaledGenerator k hk.le n).U (Real.exp ell) ∧
      (scaledGenerator k hk.le n).U (Real.exp ell) ≤ t ell) :
    Tendsto (fun ell : ℝ => Real.exp (m*ell)*logarithmicWeight ps ell*
      ‖(d ell).normalizedJost (t ell) -
        (d ell).actualPicard ((scaledGenerator k hk.le n).U (Real.exp ell)) N (t ell)‖)
        atTop (𝓝 0) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨R,C,hR,hC,hm⟩ := fixed_ray_jost_all_orders hk hn c y
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  apply mixed_picard_envelope ps _ hC.le N hN
  filter_upwards [h,hU.eventually (eventually_ge_atTop R)] with ell hh hx
  obtain ⟨hd,ht⟩ := hh
  rw [abs_of_nonneg (norm_nonneg _)]
  have hb := (hm (g.U (Real.exp ell)) hx (d ell) hd N).1 (t ell) ht
  refine hb.trans_eq ?_
  rw [g.distance_U,← Real.exp_nat_mul]
  norm_num
  rw [show C/Real.exp (2*ell)=C*Real.exp (-2*ell) by
    rw [div_eq_mul_inv,← Real.exp_neg]; congr 2 <;> ring]
  rw [neg_mul]

end M15.Normalized.ComplexGeometry
