import M15_V607G_RescaledCoefficients
import M15_V607G_FixedSourceBounds
import M15_V607B_HalfRay

/-! Extract the first two genuine, frequency-independent source
coefficients from the analytic potential germ. The growing moving-point
error is absorbed by the exponentially decaying fixed source operator. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem inverse_shift_bound {x u s a : ℝ} (hx : 0 < x) (hu : x ≤ u)
    (ha : 0 < a) (hd : u-x ≤ (s-1)/a) :
    ‖(u:ℂ)⁻¹-(x:ℂ)⁻¹‖ ≤ s/(a*x^2) := by
  have hu0 := hx.trans_le hu
  rw [← Complex.ofReal_inv,← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (inv_anti₀ hx hu |> sub_nonpos.mpr)]
  have he : -(u⁻¹-x⁻¹)=(u-x)/(u*x) := by field_simp [hx.ne',hu0.ne']
  rw [he]
  have h1 : (u-x)/(u*x) ≤ (u-x)/x^2 := by
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hu) (by positivity)
    nlinarith
  refine h1.trans ?_
  calc
    _ ≤ ((s-1)/a)/x^2 := div_le_div_of_nonneg_right hd (by positivity)
    _ ≤ s/(a*x^2) := by
      rw [div_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem inverseTruncation_one (a : ℕ → ℂ) (u : ℝ) :
    inverseTruncation a 1 u=a 0+a 1*(u:ℂ)⁻¹ := by
  simp [inverseTruncation,Finset.sum_range_succ]

theorem actual_rescaled_potential_two_terms {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∃ T C M : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
        ∀ s ≥ 1, ‖d.rescaledPotential (hk:=hk) s‖ ≤ M ∧
          ‖d.rescaledPotential (hk:=hk) s-(a 0+a 1*(x:ℂ)⁻¹)‖ ≤ C*s/x^2 := by
  let g := scaledGenerator k hk.le n
  obtain ⟨a,ha,h⟩ := actualPotential_inverse_tail hk hn c
  obtain ⟨R,hR,herr⟩ := inverseTail_bound_moving _ a h 1
  obtain ⟨S,hS,hshift⟩ := rayScaledPoint_shift_bound hk hn
  obtain ⟨L,M,hL,hM,hdec⟩ := fixed_ray_P_decay hk hn c 0
  let b : ℝ := (n:ℝ)*k
  have hb : 0 < b := by dsimp [b]; positivity
  let C := 1+‖a 2‖+‖a 1‖/b
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨a,ha,max (max R S) L,C,M,hR.trans ((le_max_left R S).trans (le_max_left _ _)),
    hC,hM.le,fun x hx d hd s hs => ?_⟩
  have hxR := (le_max_left R S).trans ((le_max_left _ L).trans hx)
  have hxS := (le_max_right R S).trans ((le_max_left _ L).trans hx)
  have hxL := (le_max_right (max R S) L).trans hx
  have hx0 := zero_lt_one.trans_le (hR.trans hxR)
  let u := rayScaledPoint g x s
  have hu : x ≤ u := rayScaledPoint_ge g hx0.le hs
  have hu0 := hx0.trans_le hu
  have hD : 0 < g.distance u := hu0.trans_le (g.distance_ge hu0.le)
  have he : d.rescaledPotential (hk:=hk) s = (g.distance u:ℂ)^4*P k n c (shifted 0 u) := by
    unfold rescaledPotential
    exact d.normalizedPotential_eq hu
  rw [he]
  constructor
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hD.le]
    refine (mul_le_mul_of_nonneg_left (hdec u (hxL.trans hu)) (by positivity)).trans_eq ?_
    change g.distance u^4*(M/g.distance u^4)=M
    field_simp [hD.ne']
  · have hr := herr x hxR u hu
    rw [inverseTruncation_one] at hr
    have hshift' := inverse_shift_bound hx0 hu hb (hshift x hxS s hs)
    have hdiff : ‖(a 0+a 1*(u:ℂ)⁻¹)-(a 0+a 1*(x:ℂ)⁻¹)‖ ≤ ‖a 1‖*(s/(b*x^2)) := by
      rw [show (a 0+a 1*(u:ℂ)⁻¹)-(a 0+a 1*(x:ℂ)⁻¹)=a 1*((u:ℂ)⁻¹-(x:ℂ)⁻¹) by ring,norm_mul]
      exact mul_le_mul_of_nonneg_left hshift' (norm_nonneg _)
    have H := norm_sub_le_norm_sub_add_norm_sub ((g.distance u:ℂ)^4*P k n c (shifted 0 u))
      (a 0+a 1*(u:ℂ)⁻¹) (a 0+a 1*(x:ℂ)⁻¹)
    refine H.trans ((add_le_add hr hdiff).trans ?_)
    unfold C
    rw [show (1+‖a 2‖)/x^2+‖a 1‖*(s/(b*x^2)) =
      ((1+‖a 2‖)+‖a 1‖/b*s)/x^2 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [norm_nonneg (a 2),norm_nonneg (a 1)]

theorem actual_fixed_source_two_terms {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∃ T C M : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
        ∀ s ≥ 1, ‖fixedSource (d.rescaledPotential (hk:=hk)) s‖ ≤ M/2 ∧
          ‖fixedSource (d.rescaledPotential (hk:=hk)) s -
            (a 0+a 1*(x:ℂ)⁻¹)*fixedSource (fun _ => 1) s‖ ≤ C/(2*x^2) := by
  obtain ⟨a,ha,T,C,M,hT,hC,hM,h⟩ := actual_rescaled_potential_two_terms hk hn c
  refine ⟨a,ha,T,C,M,hT,hC,hM,fun x hx d hd s hs => ?_⟩
  let p := d.rescaledPotential (hk:=hk)
  let A := a 0+a 1*(x:ℂ)⁻¹
  have hp := d.rescaledPotential_meas (hk:=hk) hd
  have hx0 := zero_lt_one.trans_le (hT.trans hx)
  have hb (v : ℝ) (hv : 1 ≤ v) : ‖p v‖ ≤ M*v :=
    (h x hx d hd v hv).1.trans (le_mul_of_one_le_right hM hv)
  have hb' (v : ℝ) (hv : 1 ≤ v) : ‖(fun _ : ℝ => A) v‖ ≤ ‖A‖*v :=
    le_mul_of_one_le_right (norm_nonneg _) hv
  have he (v : ℝ) (hv : 1 ≤ v) : ‖p v-A‖ ≤ (C/x^2)*v := by
    exact (h x hx d hd v hv).2.trans_eq (by ring)
  refine ⟨fixedSource_bound hp hM hb hs,?_⟩
  have hp' : StronglyMeasurable (fun _ : ℝ => A) := stronglyMeasurable_const
  have h' := fixedSource_difference hp hp' hM
    (norm_nonneg A) (div_nonneg hC (by positivity)) hb hb' he hs
  rw [show (fun _ : ℝ => A)=(fun v => A*(fun _ : ℝ => (1:ℂ)) v) by funext v; simp,
    fixedSource_const_mul _ _ hs] at h'
  exact h'.trans_eq (by ring)

end M15.Normalized.ComplexGeometry
