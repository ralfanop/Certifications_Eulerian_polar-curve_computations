import M15V641Chapter19Landen
import M15V641Chapter19ThetaAxis

/-! Identification of the elliptic integral coordinate with the actual modular
lambda on the positive imaginary axis, via integral Landen and theta duplication. -/
open Complex Set Filter
open scoped Topology
namespace M15V641.Chapter19.EllipticTheta
noncomputable section
open M15V641.Chapter19.Elliptic M15V641.Chapter19.ThetaAxis
open M15V641.Chapter19.Landen M15V641.Chapter19.Modular
set_option maxHeartbeats 500000

theorem land_u (y : ℝ) (hy : 0 < y) : land (u y) = u (y/2) := by
  have hk : u y ∈ Ioo (0:ℝ) 1 := ⟨u_pos y hy,u_lt_one y hy⟩
  have he := land_sq hk
  rw [← u_half y hy] at he
  nlinarith [(land_mem hk).1,u_pos (y/2) (by positivity)]

theorem T0_half (y : ℝ) (hy : 0 < y) : T 0 (y/2)^2 = (1+u y)*T 0 y^2 := by
  rw [(theta_half_real y hy).1]
  unfold u
  field_simp [(T_pos 0 y hy).ne']

def F (y : ℝ) := K (u y)/T 0 y^2

theorem F_half (y : ℝ) (hy : 0 < y) : F (y/2) = F y := by
  have hk : u y ∈ Ioo (0:ℝ) 1 := ⟨u_pos y hy,u_lt_one y hy⟩
  unfold F
  rw [T0_half y hy,← land_u y hy,K_landen hk]
  have hne : 1+u y ≠ 0 := by linarith [hk.1]
  field_simp [(T_pos 0 y hy).ne',hne]
  ring

theorem F_dyadic (y : ℝ) (hy : 0 < y) (n : ℕ) : F (2^n*y) = F y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (2:ℝ)^n*y := by positivity
    have he := F_half (2*((2:ℝ)^n*y)) (by positivity)
    rw [show 2*((2:ℝ)^n*y)/2=(2:ℝ)^n*y by ring] at he
    rw [pow_succ,show (2:ℝ)^n*2*y=2*(2^n*y) by ring,← he,ih]

theorem exp_decay (c : ℝ) (hc : 0 < c) : Tendsto (fun y : ℝ => Real.exp (-c*y)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).2 tendsto_id)

theorem u_tendsto_zero : Tendsto u atTop (𝓝 0) := by
  have he := exp_decay (Real.pi/2) (by positivity)
  have hB := he.const_mul (T (1/2) 1 ^ 2 * Real.exp (Real.pi/2))
  simp only [mul_zero] at hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact (u_pos y (by linarith)).le
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    convert (u_bounds y hy).2 using 1 <;> ring_nf

theorem T0_bound (y : ℝ) (hy : 0 < y) :
    T 0 y ≤ 1+2/(1-Real.exp (-Real.pi*y))*Real.exp (-Real.pi*y) := by
  have h := norm_jacobiTheta_sub_one_le (τ := I*(y:ℂ)) (by simpa [mul_im] using hy)
  rw [← theta_zero,← ofReal_zero,T_repr,← ofReal_one,← ofReal_sub,norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (T0_ge_one y hy))] at h
  simp only [mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,zero_add] at h
  linarith

theorem T0_tendsto_one : Tendsto (T 0) atTop (𝓝 1) := by
  have he := exp_decay Real.pi Real.pi_pos
  have hd := (tendsto_const_nhds (x:= (1:ℝ))).sub he
  have hb := ((tendsto_const_nhds (x:= (2:ℝ))).div hd (by norm_num)).mul he
  have hu := (tendsto_const_nhds (x:= (1:ℝ))).add hb
  norm_num at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact T0_ge_one y (by linarith)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    simpa only [neg_mul] using T0_bound y (by linarith)

theorem F_tendsto : Tendsto F atTop (𝓝 (Real.pi/2)) := by
  have hk := (K_continuousAt 0 (by norm_num)).tendsto.comp u_tendsto_zero
  have hd := T0_tendsto_one.pow 2
  simpa [F,Function.comp_def,K_zero] using hk.div hd (by norm_num)

theorem K_theta (y : ℝ) (hy : 0 < y) : K (u y) = Real.pi/2*T 0 y^2 := by
  have hd : Tendsto (fun n : ℕ => (2:ℝ)^n*y) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hy).2 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := F_tendsto.comp hd
  have hfun : F ∘ (fun n : ℕ => (2:ℝ)^n*y) = fun _ : ℕ => F y := funext (F_dyadic y hy)
  rw [hfun] at h
  have he := tendsto_nhds_unique tendsto_const_nhds h
  exact (div_eq_iff (pow_ne_zero 2 (T_pos 0 y hy).ne')).mp he

theorem T0_inversion_square (y : ℝ) (hy : 0 < y) : T 0 (y⁻¹)^2 = y*T 0 y^2 := by
  have h := theta3_inversion (I*(y:ℂ)) (by simpa [mul_im] using hy)
  rw [imag_inversion y hy,← theta_zero,← theta_zero,← ofReal_zero,T_repr,T_repr] at h
  have he : -I*(I*(y:ℂ)) = (y:ℂ) := by
    linear_combination -(y:ℂ)*Complex.I_sq
  rw [he,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, ← Complex.ofReal_cpow hy.le,← Real.sqrt_eq_rpow] at h
  have hr : T 0 (y⁻¹) = Real.sqrt y*T 0 y := by exact_mod_cast h
  rw [hr,mul_pow,Real.sq_sqrt hy.le]

theorem u_complement (y : ℝ) (hy : 0 < y) : complement (u y) = u (y⁻¹) := by
  unfold complement
  rw [← u_inversion y hy,Real.sqrt_sq (u_pos _ (inv_pos.2 hy)).le]

theorem ratio_u (y : ℝ) (hy : 0 < y) : ratio (u y) = y := by
  unfold ratio
  rw [u_complement y hy,K_theta _ (inv_pos.2 hy),K_theta y hy,T0_inversion_square y hy]
  field_simp [Real.pi_ne_zero,(T_pos 0 y hy).ne']
  ring

theorem lambda_elliptic_inverse (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) :
    0 < ratio k ∧ lambda (I*(ratio k:ℂ)) = (k:ℂ)^2 := by
  obtain ⟨y,hy,he⟩ := u_surjective k hk
  have h := ratio_u y hy
  rw [he] at h
  rw [h,lambda_repr,he]
  exact ⟨hy, by push_cast; rfl⟩

theorem lambda_elliptic_unique (k y : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) (hy : 0 < y) :
    lambda (I*(y:ℂ)) = (k:ℂ)^2 ↔ y = ratio k := by
  constructor
  · intro h
    rw [lambda_repr] at h
    have hs : u y^2 = k^2 := by exact_mod_cast h
    have he : u y = k := by nlinarith [u_pos y hy,hk.1]
    rw [← he,ratio_u y hy]
  · intro h
    rw [h]
    exact (lambda_elliptic_inverse k hk).2

/-- The actual elliptic coordinate realizes the level-two Fricke involution. -/
theorem fricke_elliptic (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) :
    lambda (-2/(I*(ratio k:ℂ))) = (((1-k)/(1+k):ℝ):ℂ)^2 := by
  obtain ⟨hy,he⟩ := lambda_elliptic_inverse k hk
  exact M15V641.Chapter19.FrickePositive.fricke_at_radius _ _ hy hk.1 he

theorem fricke_coordinate (k : ℝ) (hk : k ∈ Ioo (0:ℝ) 1) :
    ratio ((1-k)/(1+k)) = 2/ratio k := by
  have hq : (1-k)/(1+k) ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact div_pos (sub_pos.mpr hk.2) (by linarith [hk.1])
    · apply (div_lt_one (by linarith [hk.1])).2
      linarith [hk.1]
  have hy := ratio_pos hk
  have he : -2/(I*(ratio k:ℂ)) = I*((2/ratio k:ℝ):ℂ) := by
    push_cast
    field_simp [I_ne_zero,ofReal_ne_zero.2 hy.ne']
    linear_combination -(2*(ratio k:ℂ))*Complex.I_sq
  have hf := fricke_elliptic k hk
  rw [he] at hf
  exact ((lambda_elliptic_unique _ _ hq (by positivity)).mp hf).symm

theorem ratio_tendsto_zero_endpoint : Tendsto ratio (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨k,hk,hM⟩ := ratio_unbounded M
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk.1)] with x hx hxk
  change 0 < x at hx
  change x < k at hxk
  exact hM.le.trans ((ratio_strictAnti ⟨hx,hxk.trans hk.2⟩ hk hxk).le)

end
end M15V641.Chapter19.EllipticTheta

#print axioms M15V641.Chapter19.EllipticTheta.land_u
#print axioms M15V641.Chapter19.EllipticTheta.T0_half
#print axioms M15V641.Chapter19.EllipticTheta.F
#print axioms M15V641.Chapter19.EllipticTheta.F_half
#print axioms M15V641.Chapter19.EllipticTheta.F_dyadic
#print axioms M15V641.Chapter19.EllipticTheta.exp_decay
#print axioms M15V641.Chapter19.EllipticTheta.u_tendsto_zero
#print axioms M15V641.Chapter19.EllipticTheta.T0_bound
#print axioms M15V641.Chapter19.EllipticTheta.T0_tendsto_one
#print axioms M15V641.Chapter19.EllipticTheta.F_tendsto
#print axioms M15V641.Chapter19.EllipticTheta.K_theta
#print axioms M15V641.Chapter19.EllipticTheta.T0_inversion_square
#print axioms M15V641.Chapter19.EllipticTheta.u_complement
#print axioms M15V641.Chapter19.EllipticTheta.ratio_u
#print axioms M15V641.Chapter19.EllipticTheta.lambda_elliptic_inverse
#print axioms M15V641.Chapter19.EllipticTheta.lambda_elliptic_unique
#print axioms M15V641.Chapter19.EllipticTheta.fricke_elliptic
#print axioms M15V641.Chapter19.EllipticTheta.fricke_coordinate
#print axioms M15V641.Chapter19.EllipticTheta.ratio_tendsto_zero_endpoint
