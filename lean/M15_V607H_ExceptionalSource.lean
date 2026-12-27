import M15_V607G_ExplicitGerm

/-! At c=1/2 the first two coefficients vanish. A separate scaling
extracts the nontrivial inverse-square source, rather than reporting
the zero first-order approximation as the exceptional leading term. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem squared_ratio_shift_bound {x u s a : ℝ} (hx : 0 < x) (hu : x ≤ u) (ha : 0 < a)
    (hs : 1 ≤ s) (hd : u-x ≤ (s-1)/a) :
    ‖(x:ℂ)^2*(u:ℂ)⁻¹^2-1‖ ≤ 2*s/(a*x) := by
  have hu0 := hx.trans_le hu
  have hr : 0 ≤ x/u ∧ x/u ≤ 1 := ⟨by positivity,(div_le_one hu0).mpr hu⟩
  rw [show (x:ℂ)^2*(u:ℂ)⁻¹^2-1=((x/u:ℝ)^2-1:ℝ) by push_cast; ring,norm_real,
    Real.norm_eq_abs,abs_of_nonpos (by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)])]
  have h1 : 1-x/u ≤ s/(a*x) := by
    rw [show 1-x/u=(u-x)/u by field_simp [hu0.ne']]
    have h2 := (div_le_div_of_nonneg_left (sub_nonneg.mpr hu) hx hu).trans
      (div_le_div_of_nonneg_right hd hx.le)
    refine h2.trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : 0 ≤ 1-x/u := sub_nonneg.mpr hr.2
  rw [show -((x/u)^2-1)=(1-x/u)*(1+x/u) by ring]
  refine (mul_le_mul h1 (by linarith [hr.2] : 1+x/u≤2) (by linarith [hr.1]) (by positivity)).trans_eq ?_
  ring

theorem exceptional_rescaled_source_approx {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ T C M : ℝ, 1 ≤ T ∧ 0 ≤ C ∧ 0 ≤ M ∧
      ∀ x ≥ T, ∀ d : RayData k n (1/2) 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
        ∀ s ≥ 1,
          ‖(x:ℂ)^2*d.rescaledPotential (hk:=hk) s‖ ≤ M ∧
          ‖(x:ℂ)^2*d.rescaledPotential (hk:=hk) s-halfBeta k n‖ ≤ C*s/x := by
  let g := scaledGenerator k hk.le n
  obtain ⟨a,ha,h⟩ := actualPotential_inverse_tail hk hn (1/2)
  have he := germCoefficient_unique hk hn (1/2) a ha
  subst a
  -- The unique analytic germ is the explicitly computed coefficient family.
  obtain ⟨R,hR,herr⟩ := inverseTail_bound_moving _ (germCoefficient k n (1/2)) h 2
  obtain ⟨S,hS,hshift⟩ := rayScaledPoint_shift_bound hk hn
  let B := 1+‖germCoefficient k n (1/2) 3‖
  let m : ℝ := (n:ℝ)*k
  have hm : 0 < m := by unfold m; positivity
  let C := B+2*‖halfBeta k n‖/m
  let M := B+‖halfBeta k n‖
  refine ⟨max R S,C,M,hR.trans (le_max_left _ _),by unfold C B; positivity,
    by unfold M B; positivity,fun x hx d hd s hs => ?_⟩
  have hxR := (le_max_left R S).trans hx
  have hxS := (le_max_right R S).trans hx
  have hx1 := hR.trans hxR
  have hx0 := zero_lt_one.trans_le hx1
  let u := rayScaledPoint g x s
  have hu : x ≤ u := rayScaledPoint_ge g hx0.le hs
  have hu0 := hx0.trans_le hu
  have hr := herr x hxR u hu
  have htrunc : inverseTruncation (germCoefficient k n (1/2)) 2 u=halfBeta k n*(u:ℂ)⁻¹^2 := by
    rw [show (2:ℕ)=1+1 by decide,inverseTruncation_succ,inverseTruncation_one,
      germCoefficient_half_zero,germCoefficient_half_one,germCoefficient_half_two]
    simp
  rw [htrunc] at hr
  have hval : d.rescaledPotential (hk:=hk) s=(g.distance u:ℂ)^4*P k n (1/2) (shifted 0 u) := by
    unfold rescaledPotential
    exact d.normalizedPotential_eq hu
  rw [← hval] at hr
  let p : ℂ := d.rescaledPotential (hk:=hk) s
  let b : ℂ := halfBeta k n
  let X : ℂ := (x:ℂ)^2
  let U : ℂ := (u:ℂ)⁻¹^2
  change ‖p-b*U‖ ≤ B/x^3 at hr
  change ‖X*p‖ ≤ M ∧ ‖X*p-b‖ ≤ C*s/x
  have he1 : ‖X*p-b*(X*U)‖ ≤ B/x := by
    rw [show X*p-b*(X*U)=X*(p-b*U) by ring, norm_mul]
    have hX : ‖X‖=x^2 := by dsimp [X]; rw [norm_pow,norm_real,Real.norm_of_nonneg hx0.le]
    rw [hX]
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by field_simp [hx0.ne']; ring)
  have hratio : ‖X*U‖ ≤ 1 := by
    dsimp [X,U]
    rw [norm_mul,norm_pow,norm_pow,norm_inv,norm_real,norm_real,Real.norm_of_nonneg hx0.le,Real.norm_of_nonneg hu0.le]
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by rw [← div_eq_mul_inv]; exact (div_le_one hu0).mpr hu)
  have hB : 0 ≤ B := by unfold B; positivity
  constructor
  · have he : ‖X*p‖ ≤ ‖X*p-b*(X*U)‖+‖b*(X*U)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X*p-b*(X*U)) (b*(X*U))
    have hlast : ‖b*(X*U)‖ ≤ ‖b‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hratio
    exact he.trans (add_le_add (he1.trans (div_le_self hB hx1)) hlast)
  · have he2 : ‖X*U-1‖ ≤ 2*s/(m*x) := squared_ratio_shift_bound hx0 hu hm hs (hshift x hxS s hs)
    have hdiff : ‖b*(X*U)-b‖ ≤ ‖b‖*(2*s/(m*x)) := by
      rw [← mul_sub_one,norm_mul]
      exact mul_le_mul_of_nonneg_left he2 (norm_nonneg _)
    refine (norm_sub_le_norm_sub_add_norm_sub (X*p) (b*(X*U)) b).trans ((add_le_add he1 hdiff).trans ?_)
    change B/x+‖b‖*(2*s/(m*x)) ≤ (B+2*‖b‖/m)*s/x
    rw [show B/x+‖b‖*(2*s/(m*x))=(B+2*‖b‖/m*s)/x by ring]
    apply div_le_div_of_nonneg_right _ hx0.le
    calc
      _ ≤ B*s+2*‖b‖/m*s := add_le_add_right (le_mul_of_one_le_right hB hs) _
      _ = _ := by ring

end M15.Normalized.ComplexGeometry
