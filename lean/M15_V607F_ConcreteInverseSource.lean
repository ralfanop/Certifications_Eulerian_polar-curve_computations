import M15_V607F_MixedProfileTruncation
import M15_V607F_InverseTailBound
import M15_V607D_ProperExpansion
import M15_V590S_ActualArc

/-! Concrete inverse-source expansion, uniform on the real outgoing
Eulerian ray, with both independent truncation indices. The source
coefficients come from the actual rational potential germ. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem actualPotential_inverse_tail {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ L : ℕ, Tendsto (fun u : ℝ => (u:ℂ)^L*
        (((scaledGenerator k hk.le n).distance u:ℂ)^4*P k n c (shifted 0 u)-
          inverseTruncation a L u)) atTop (𝓝 0) := by
  obtain ⟨a,ha,h⟩ := proper4_P_all_inverse_orders hk hn (B:=0) le_rfl c
  refine ⟨a,ha,fun L => ?_⟩
  have ht : Tendsto (fun u : ℝ => (u,(0:ℝ))) atTop (tailFilter 0) := by
    simpa only [abs_zero] using tailFilter_fixed 0
  apply ((h L).comp ht).congr
  intro u
  simp only [Function.comp_def,continuedDistance_real,inverseTruncation,shifted,Complex.ofReal_zero,zero_mul,add_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The same potential germ supplies every inverse-generator truncation,
for every radial layer. Constants are independent of t, x and q on the
real outgoing ray. -/
theorem actual_mixed_profile_coefficients {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∀ L : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
        ∀ x ≥ T, ∀ {q : ℂ} (d : RayData k n c 0 q), d.R ≤ x →
          ∀ j : ℕ, ∀ t ≥ x,
            ‖d.radialProfileCoefficient x j t-(d.mixedProfilePolynomial a x L j t).eval ((x:ℂ)⁻¹)‖ ≤ H j/x^(L+1) := by
  let g := scaledGenerator k hk.le n
  obtain ⟨a,ha,h⟩ := actualPotential_inverse_tail hk hn c
  refine ⟨a,ha,fun L => ?_⟩
  obtain ⟨R,hR,herr⟩ := inverseTail_bound_moving _ a h L
  obtain ⟨S,C,hS,hC,hdec⟩ := fixed_ray_P_decay hk hn c 0
  obtain ⟨J,hJ,hjac⟩ := fixed_ray_J_upper hk hn 0
  let B := (C+∑ i ∈ Finset.range (L+1), ‖a i‖)/3
  let H := fun j => catalanLipschitz 1 B j*((1+‖a (L+1)‖)/3)
  have hB : 0 ≤ B := by
    unfold B
    exact div_nonneg (add_nonneg hC.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (by norm_num)
  refine ⟨max (max R S) J,hR.trans ((le_max_left R S).trans (le_max_left _ _)),H,fun j => ?_,?_⟩
  · exact mul_nonneg (catalanLipschitz_nonneg zero_le_one hB j) (by positivity)
  intro x hx q d hd j t ht
  have hxR := (le_max_left R S).trans ((le_max_left _ J).trans hx)
  have hxS := (le_max_right R S).trans ((le_max_left _ J).trans hx)
  have hxJ := (le_max_right (max R S) J).trans hx
  have hx1 := hR.trans hxR
  have hx0 := zero_lt_one.trans_le hx1
  let ε := (1+‖a (L+1)‖)/x^(L+1)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hb (u : ℝ) (hu : x ≤ u) : ‖d.normalizedPotential x u‖ ≤ C := by
    have hp : 0 < g.distance u := (hx0.trans_le hu).trans_le (g.distance_ge (hx0.le.trans hu))
    rw [d.normalizedPotential_eq hu,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    refine (mul_le_mul_of_nonneg_left (hdec u (hxS.trans hu)) (by positivity)).trans_eq ?_
    change g.distance u^4*(C/g.distance u^4)=C
    field_simp [hp.ne']
  have he (u : ℝ) (hu : x ≤ u) :
      ‖d.normalizedPotential x u-∑ i ∈ Finset.range (L+1), a i*(u:ℂ)⁻¹^i‖ ≤ ε := by
    rw [d.normalizedPotential_eq hu]
    exact herr x hxR u hu
  refine (d.mixedProfilePolynomial_error a hx1 hd (fun u hu => hjac u (hxJ.trans hu))
    L hC.le hε hb he j t ht).trans_eq ?_
  unfold H ε B
  ring

/-- All radial layers and all source truncation orders at the moving
cutoff, for the genuine nonlinear Volterra equation. The errors of the
separate radial layers are not absorbed into the radial power gap. -/
theorem actual_mixed_profile_remainder {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∃ E : ℕ → ℝ, (∀ N, 0 ≤ E N) ∧
      ∀ L : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
        ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R < x →
          ∀ N : ℕ, ∀ t ≥ x,
            ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t-
                d.mixedProfileTruncation a x N L t‖ ≤
              E N*(1/(scaledGenerator k hk.le n).distance x^2)^(N+1)+
              (∑ j ∈ Finset.range (N+1), H j*(1/(scaledGenerator k hk.le n).distance x^2)^j)/x^(L+1) := by
  obtain ⟨a,ha,hm⟩ := actual_mixed_profile_coefficients hk hn c
  obtain ⟨T,C,hT,hC,E,hE,hR⟩ := fixed_ray_radial_coefficients hk hn c 0
  refine ⟨a,ha,E,hE,fun L => ?_⟩
  obtain ⟨S,hS,H,hH,h⟩ := hm L
  refine ⟨max T S,hS.trans (le_max_right _ _),H,hH,fun x hx d hd N t ht => ?_⟩
  have hxS := (le_max_right T S).trans hx
  have hx0 := zero_lt_one.trans_le (hS.trans hxS)
  have h1 := (hR x ((le_max_left T S).trans hx) d hd N t ht).2
  have h2 := d.mixedProfileTruncation_error a hx0 N L t H (fun j _ => h x hxS d hd.le j t ht)
  calc
    _ ≤ ‖d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t-d.radialProfileTruncation x N t‖+
        ‖d.radialProfileTruncation x N t-d.mixedProfileTruncation a x N L t‖ := by
      rw [show d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t-d.mixedProfileTruncation a x N L t =
          (d.scaledRiccati (rayScale (scaledGenerator k hk.le n) x) t-d.radialProfileTruncation x N t)+
          (d.radialProfileTruncation x N t-d.mixedProfileTruncation a x N L t) by ring]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

end M15.Normalized.ComplexGeometry
