import M15_V590S_RayRescaling

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

/-- Exact change of variables from the generator coordinate to
s=distance(t)/distance(x) for each concrete outgoing ray. -/
theorem ray_born_scaled_identity {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R,
      ∀ d : RayData k n c y (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
        ((scaledGenerator k hk.le n).distance x:ℂ)^3*d.bornTail x =
          ∫ s in Ioi (1:ℝ), rayScaledIntegrand k hk.le n c y x s := by
  obtain ⟨R,hR,hcont⟩ := rayScaledIntegrand_continuousOn hk hn c y
  obtain ⟨T,C,hT,hC,hbound⟩ := rayScaledIntegrand_uniform hk hn c hy
  let g := scaledGenerator k hk.le n
  refine ⟨max R T,hR.trans_le (le_max_left _ _),fun x hx d hd => ?_⟩
  have hxR := (le_max_left R T).trans hx
  have hxT := (le_max_right R T).trans hx
  have hx0 := hR.trans_le hxR
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  let f := fun t => g.distance t/g.distance x
  let f' := fun t => g.D t/g.distance x
  let K := rayScaledIntegrand k hk.le n c y x
  have hf : Continuous f := g.distance_cont.div_const _
  have hft : Tendsto f atTop atTop := by
    simp only [f,div_eq_mul_inv,mul_comm]
    exact (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hp)).mpr (real_distance_atTop hk n)
  have hff (t : ℝ) : HasDerivAt f (f' t) t := (g.distance_deriv t).div_const _
  have hfx : f x=1 := div_self hp.ne'
  have hfmono : StrictMono f := fun a b hab => (div_lt_div_iff_of_pos_right hp).mpr (g.distance_strictMono hab)
  have him : f '' Ioi x ⊆ Ioi 1 := by
    rintro _ ⟨t,ht,rfl⟩
    rw [← hfx]
    exact hfmono ht
  have him' : f '' Ici x ⊆ Ici 1 := by
    rintro _ ⟨t,ht,rfl⟩
    rw [← hfx]
    exact hfmono.monotone ht
  have hi : IntegrableOn K (Ioi 1) := by
    have h := (integrableOn_Ioi_rpow_of_lt (a:=(-4:ℝ)) (by norm_num) zero_lt_one).const_mul C
    have h' : IntegrableOn (fun s : ℝ => C/s^4) (Ioi 1) := by
      apply h.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.rpow_neg (zero_lt_one.trans hs).le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
      ring
    exact h'.mono' ((hcont x hxR).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hbound x hxT s hs.le)
  have hi' : IntegrableOn K (Ici 1) := integrableOn_Ici_iff_integrableOn_Ioi.mpr hi
  have hsame (t : ℝ) (ht : x ≤ t) :
      f' t • K (f t) = (g.distance x:ℂ)^3*(d.sourcePhase t*d.weight t) := by
    have ht0 := hx0.trans_le ht
    have hpt : 0 < g.distance t := ht0.trans_le (g.distance_ge ht0.le)
    have htne : (g.distance t:ℂ) ≠ 0 := by exact_mod_cast hpt.ne'
    have hxne : (g.distance x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hDne : (g.D t:ℂ) ≠ 0 := by exact_mod_cast (g.D_pos t).ne'
    have hrt : rayScaledPoint g x (f t)=t := by
      unfold rayScaledPoint f
      rw [mul_div_cancel₀ _ hp.ne',g.U_distance]
    unfold K rayScaledIntegrand
    change f' t • ((g.distance (rayScaledPoint g x (f t)):ℂ)^4*
      (P k n c (shifted y (rayScaledPoint g x (f t)))*Jplus k n (shifted y (rayScaledPoint g x (f t))))/
      (g.D (rayScaledPoint g x (f t)):ℂ)/(f t:ℂ)^4*
      Complex.exp (-2*continuedDistance k hk.le n (rayScaledPoint g x (f t)) y/(g.distance x:ℂ))) = _
    rw [hrt,d.weight_exact (hd.trans ht),sourcePhase,d.coordinate_exact (hd.trans ht),Complex.real_smul]
    dsimp [f,f']
    push_cast
    have he : 2*I*(I/(g.distance x:ℂ))*continuedDistance k hk.le n t y=
        -2*continuedDistance k hk.le n t y/(g.distance x:ℂ) := by
      rw [← mul_div_assoc,mul_assoc (2:ℂ) I I,Complex.I_mul_I]
      ring
    rw [he]
    field_simp [htne,hxne,hDne] <;> ring
  have hg2 : IntegrableOn (fun t => f' t • (K ∘ f) t) (Ici x) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply ((d.bornTail_integrable hd).const_mul ((g.distance x:ℂ)^3)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hsame t ht.le).symm
  have hcv := integral_comp_smul_deriv_Ioi (g:=K) hf.continuousOn hft
    (fun t _ => (hff t).hasDerivWithinAt) ((hcont x hxR).mono him) (hi'.mono_set him') hg2
  rw [hfx] at hcv
  rw [← hcv,bornTail,← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (hsame t ht.le).symm

end M15.Normalized.ComplexGeometry

namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData

theorem scaled_ray_freeCross_limit {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {y : ℝ} (hy : phase k n y=1) (F : ℝ → ℂ)
    (hF : ∀ᶠ x in atTop, ∃ d : RayData k n c y
      (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x ∧
      F x = ((scaledGenerator k hk.le n).distance x:ℂ)^3*
      freeCross (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x) (d.spatialMomentum x)) :
    Tendsto F atTop
      (𝓝 (-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ))))) := by
  let g := scaledGenerator k hk.le n
  let B := fun x => ∫ s in Ioi (1:ℝ), rayScaledIntegrand k hk.le n c y x s
  obtain ⟨R,hR,he⟩ := ray_born_scaled_identity hk hn c hy
  obtain ⟨T,C,hT,hC,herr⟩ := actual_ray_born_error hk hn c hy
  have hsmall : Tendsto (fun x => F x+B x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop hk n)).pow 2
    have h' := h.const_mul C
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h'
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h'
    filter_upwards [hF,eventually_ge_atTop (max R T)] with x hx hx'
    obtain ⟨d,hd,hF'⟩ := hx
    have hxR := (le_max_left R T).trans hx'
    have hxT := (le_max_right R T).trans hx'
    have hx0 := hR.trans_le hxR
    have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
    have hb := he x hxR d hd
    change (g.distance x:ℂ)^3*d.bornTail x=B x at hb
    rw [hF',← hb,← mul_add,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
    have hh := mul_le_mul_of_nonneg_left (herr x hxT d hd) (show 0 ≤ g.distance x^3 by positivity)
    refine hh.trans_eq ?_
    change g.distance x^3*(C/g.distance x^5) = C*(g.distance x)⁻¹^2
    field_simp [hp.ne'] <;> ring
  have h := hsmall.sub (rayScaled_integral_limit hk hn c hy)
  simp only [zero_sub] at h
  exact h.congr (fun x => by change F x+B x-B x=F x; ring)

theorem actual_turn_ray_cross_cancel {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (j : ℤ) (F₀ Fj : ℝ → ℂ)
    (hF₀ : ∀ᶠ x in atTop, ∃ d : RayData k n c 0
      (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x ∧
      F₀ x = ((scaledGenerator k hk.le n).distance x:ℂ)^3*
      freeCross (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x) (d.spatialMomentum x))
    (hFj : ∀ᶠ x in atTop, ∃ d : RayData k n c (turnShift k n j)
      (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x ∧
      Fj x = ((scaledGenerator k hk.le n).distance x:ℂ)^3*
      freeCross (1/((scaledGenerator k hk.le n).distance x:ℂ)) (d.coordinate x) (d.jost x) (d.spatialMomentum x)) :
    Tendsto (fun x => Fj x-F₀ x) atTop (𝓝 0) := by
  have h := (scaled_ray_freeCross_limit hk hn c (phase_turnShift hk hn j) Fj hFj).sub
    (scaled_ray_freeCross_limit hk hn c (by simp [phase] : phase k n 0=1) F₀ hF₀)
  simpa only [sub_self] using h

end M15.Normalized.ComplexGeometry
