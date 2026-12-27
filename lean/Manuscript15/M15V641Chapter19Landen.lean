import M15V641Chapter19Elliptic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The ascending Landen transformation for the actual complete elliptic
integral, proved by the arcsine change of variable on [0,π/2]. -/
open Real Set MeasureTheory
open scoped Interval
namespace M15V641.Chapter19.Landen
noncomputable section
open M15V641.Chapter19.Elliptic
set_option maxHeartbeats 600000

def land (k : ℝ) := 2*Real.sqrt k/(1+k)
def D (k x : ℝ) := 1+k*(Real.sin x)^2
def P (k x : ℝ) := (1+k)*Real.sin x / D k x
def phi (k x : ℝ) := Real.arcsin (P k x)
def phiDeriv (k x : ℝ) :=
  (1+k)*(1-k*(Real.sin x)^2)/(D k x * Real.sqrt (1-k^2*(Real.sin x)^2))

theorem D_pos {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : 0 < D k x := by unfold D; positivity

theorem land_sq {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    land k ^ 2 = 4*k/(1+k)^2 := by
  unfold land
  rw [div_pow,mul_pow,Real.sq_sqrt hk.1.le]
  norm_num

theorem land_mem {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : land k ∈ Ioo (0:ℝ) 1 := by
  have hk0 : 0 < k := hk.1
  have hd : 0 < 1+k := by linarith
  have hp : 0 < land k := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hk0)) hd
  have hsq := land_sq hk
  have hlt : land k ^ 2 < 1 := by
    rw [hsq]
    apply (div_lt_iff₀ (pow_pos hd 2)).2
    have hn := sq_pos_of_ne_zero (sub_ne_zero.2 hk.2.ne)
    nlinarith
  exact ⟨hp,by nlinarith⟩

theorem sin_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
    0 ≤ Real.sin x ∧ Real.sin x ≤ 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos]),Real.sin_le_one x⟩

theorem P_bounds {k x : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) : 0 ≤ P k x ∧ P k x ≤ 1 := by
  obtain ⟨hs,hs'⟩ := sin_bounds hx
  have hks : k*Real.sin x ≤ 1 := (mul_le_of_le_one_right hk.1.le hs').trans hk.2.le
  unfold P
  refine ⟨div_nonneg (mul_nonneg (by linarith [hk.1]) hs) (D_pos hk.1.le x).le,?_⟩
  apply (div_le_iff₀ (D_pos hk.1.le x)).2
  unfold D
  nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hks)]

theorem P_lt_one {k x : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) (Real.pi/2)) : P k x < 1 := by
  have hs : Real.sin x < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1,Real.pi_pos]) le_rfl hx.2
  have hks : k*Real.sin x < 1 :=
    (mul_le_of_le_one_right hk.1.le hs.le).trans_lt hk.2
  unfold P
  apply (div_lt_iff₀ (D_pos hk.1.le x)).2
  unfold D
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hks)]

theorem phi_zero (k : ℝ) : phi k 0 = 0 := by simp [phi,P,D]
theorem phi_endpoint {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    phi k (Real.pi/2) = Real.pi/2 := by
  unfold phi P D
  simp [Real.sin_pi_div_two,show 1+k ≠ 0 by linarith [hk.1],Real.arcsin_one]

theorem P_continuous {k : ℝ} (hk : 0 ≤ k) : Continuous (P k) := by
  unfold P
  exact (by fun_prop : Continuous (fun x => (1+k)*Real.sin x)).div
    (by unfold D; fun_prop) (fun x => (D_pos hk x).ne')

theorem phi_continuous {k : ℝ} (hk : 0 ≤ k) : Continuous (phi k) :=
  Real.continuous_arcsin.comp (P_continuous hk)

theorem phiDeriv_continuous {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    Continuous (phiDeriv k) := by
  have hk' : |k| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  unfold phiDeriv
  exact (by fun_prop : Continuous (fun x => (1+k)*(1-k*(Real.sin x)^2))).div
    (by unfold D; fun_prop) (fun x => mul_ne_zero (D_pos hk.1.le x).ne'
      (Real.sqrt_pos.2 (radicand_pos k x hk')).ne')

theorem P_deriv {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    HasDerivAt (P k) ((1+k)*Real.cos x*(1-k*(Real.sin x)^2)/(D k x)^2) x := by
  have h1 := (Real.hasDerivAt_sin x).const_mul (1+k)
  have h2 := (((Real.hasDerivAt_sin x).pow 2).const_mul k).const_add 1
  have h := h1.div h2 (D_pos hk x).ne'
  convert h using 1
  unfold D
  simp only [Nat.cast_ofNat,pow_one,show (2:ℕ)-1=1 by decide]
  field_simp
  ring

theorem sqrt_P {k x : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
    Real.sqrt (1-(P k x)^2) = Real.cos x * Real.sqrt (1-k^2*(Real.sin x)^2)/D k x := by
  have hk' : |k| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have hnon : 0 ≤ Real.cos x * Real.sqrt (1-k^2*(Real.sin x)^2)/D k x := by
    exact div_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (D_pos hk.1.le x).le
  rw [← Real.sqrt_sq hnon]
  congr 1
  rw [div_pow,mul_pow,Real.sq_sqrt (radicand_pos k x hk').le]
  unfold P
  field_simp [(D_pos hk.1.le x).ne']
  unfold D
  linear_combination -(1-k^2*(Real.sin x)^2) * (Real.sin_sq_add_cos_sq x)

theorem phi_hasDerivAt {k x : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) (Real.pi/2)) :
    HasDerivAt (phi k) (phiDeriv k x) x := by
  have hx' : x ∈ Icc (0:ℝ) (Real.pi/2) := ⟨hx.1.le,hx.2.le⟩
  have h0 := (P_bounds hk hx').1
  have h1 := P_lt_one hk hx
  have hφ := (Real.hasDerivAt_arcsin (show P k x ≠ -1 by linarith) h1.ne).comp x (P_deriv hk.1.le x)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have hk' : |k| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  have hs := Real.sqrt_pos.2 (radicand_pos k x hk')
  convert hφ using 1
  rw [sqrt_P hk hx']
  unfold phiDeriv
  field_simp [(D_pos hk.1.le x).ne',hc.ne',hs.ne']
  ring

theorem sqrt_land_phi {k x : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
    Real.sqrt (1-(land k)^2*(Real.sin (phi k x))^2) =
      (1-k*(Real.sin x)^2)/D k x := by
  obtain ⟨hp,hp'⟩ := P_bounds hk hx
  have hs : (Real.sin x)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
  have hn : 0 < 1-k*(Real.sin x)^2 := by
    nlinarith [hk.2,mul_nonneg hk.1.le (sub_nonneg.mpr hs)]
  have hnon := div_nonneg hn.le (D_pos hk.1.le x).le
  rw [← Real.sqrt_sq hnon,land_sq hk]
  unfold phi
  rw [Real.sin_arcsin (by linarith) hp']
  congr 1
  unfold P
  have hkp : 1+k ≠ 0 := by linarith [hk.1]
  field_simp [(D_pos hk.1.le x).ne',hkp]
  unfold D
  ring

theorem landen_integrand {k x : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
    integrand (land k) (phi k x) * phiDeriv k x = (1+k)*integrand k x := by
  have hs : (Real.sin x)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
  have hn : 0 < 1-k*(Real.sin x)^2 := by
    nlinarith [hk.2,mul_nonneg hk.1.le (sub_nonneg.mpr hs)]
  have hk' : |k| < 1 := by rw [abs_of_pos hk.1]; exact hk.2
  have hR := Real.sqrt_pos.2 (radicand_pos k x hk')
  unfold integrand phiDeriv
  rw [sqrt_land_phi hk hx]
  field_simp [(D_pos hk.1.le x).ne',hn.ne',hR.ne']
  ring

/-- Ascending Landen integral identity; no external elliptic function axiom. -/
theorem K_landen {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) :
    K (land k) = (1+k)*K k := by
  have hp : 0 ≤ Real.pi/2 := by positivity
  have hk' : |land k| < 1 := by rw [abs_of_pos (land_mem hk).1]; exact (land_mem hk).2
  have he := intervalIntegral.integral_comp_mul_deriv'' (f := phi k) (f' := phiDeriv k)
    (g := integrand (land k)) (a := 0) (b := Real.pi/2)
    (phi_continuous hk.1.le).continuousOn
    (fun x hx => (phi_hasDerivAt hk (by simpa [min_eq_left hp,max_eq_right hp] using hx)).hasDerivWithinAt)
    (phiDeriv_continuous hk).continuousOn (integrand_continuous _ hk').continuousOn
  rw [phi_zero,phi_endpoint hk] at he
  unfold K
  rw [← he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp] at hx
  exact landen_integrand hk hx

end
end M15V641.Chapter19.Landen

#print axioms M15V641.Chapter19.Landen.land
#print axioms M15V641.Chapter19.Landen.D
#print axioms M15V641.Chapter19.Landen.P
#print axioms M15V641.Chapter19.Landen.phi
#print axioms M15V641.Chapter19.Landen.phiDeriv
#print axioms M15V641.Chapter19.Landen.D_pos
#print axioms M15V641.Chapter19.Landen.land_sq
#print axioms M15V641.Chapter19.Landen.land_mem
#print axioms M15V641.Chapter19.Landen.sin_bounds
#print axioms M15V641.Chapter19.Landen.P_bounds
#print axioms M15V641.Chapter19.Landen.P_lt_one
#print axioms M15V641.Chapter19.Landen.phi_zero
#print axioms M15V641.Chapter19.Landen.phi_endpoint
#print axioms M15V641.Chapter19.Landen.P_continuous
#print axioms M15V641.Chapter19.Landen.phi_continuous
#print axioms M15V641.Chapter19.Landen.phiDeriv_continuous
#print axioms M15V641.Chapter19.Landen.P_deriv
#print axioms M15V641.Chapter19.Landen.sqrt_P
#print axioms M15V641.Chapter19.Landen.phi_hasDerivAt
#print axioms M15V641.Chapter19.Landen.sqrt_land_phi
#print axioms M15V641.Chapter19.Landen.landen_integrand
#print axioms M15V641.Chapter19.Landen.K_landen
