import M15_V590K_HolomorphicJostAudit

/-! The positive real square root of the exact metric has a single
holomorphic branch across the regular convex strip. This construction
does not assume the metric takes values in the principal slit plane. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.HolomorphicVolterra

def jacLogDerivative (k : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  H1 k n z * H2 k n z / S k n z

theorem jacLogDerivative_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ regular k n) :
    AnalyticAt ℂ (jacLogDerivative k n) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(regular_open k n).mem_nhds hz] with w hw
  exact ((H1_entire k n w).mul (H2_entire k n w)).div (S_entire k n w) hw.2

def globalJ (k : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  J k n 0 * Complex.exp (primitive 0 (jacLogDerivative k n) z)

theorem globalJ_ne (k : ℝ) (n : ℕ) (z : ℂ) : globalJ k n z ≠ 0 :=
  mul_ne_zero (J_ne k n (jacDomain_real k n 0)) (Complex.exp_ne_zero _)

theorem globalJ_zero (k : ℝ) (n : ℕ) : globalJ k n 0 = J k n 0 := by
  simp [globalJ,primitive_anchor]

theorem globalJ_deriv (k : ℝ) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) {z : ℂ} (hz : z ∈ globalStrip B) :
    HasDerivAt (globalJ k n) (jacLogDerivative k n z * globalJ k n z) z := by
  have h := primitive_hasDeriv (globalStrip_convex B) (globalStrip_open B)
    (show (0:ℂ) ∈ globalStrip B by simpa using globalStrip_real hB 0) hz
    (fun w hw => jacLogDerivative_analytic k n (hreg hw))
  convert h.cexp.const_mul (J k n 0) using 1
  unfold globalJ
  ring

theorem globalJ_analytic (k : ℝ) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) :
    AnalyticOnNhd ℂ (globalJ k n) (globalStrip B) := by
  rw [Complex.analyticOnNhd_iff_differentiableOn (globalStrip_open B)]
  exact fun _ hz => (globalJ_deriv k n hB hreg hz).differentiableAt.differentiableWithinAt

theorem globalJ_sq (k : ℝ) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) {z : ℂ} (hz : z ∈ globalStrip B) :
    globalJ k n z ^ 2 = S k n z := by
  let f := fun w => globalJ k n w ^ 2 / S k n w
  have hd (w : ℂ) (hw : w ∈ globalStrip B) : HasDerivAt f 0 w := by
    have h := ((globalJ_deriv k n hB hreg hw).pow 2).div (S_deriv k n w) (hreg hw).2
    apply h.congr_deriv
    unfold jacLogDerivative
    field_simp [(hreg hw).2]
    ring
  have hzero : (0:ℂ) ∈ globalStrip B := by simpa using globalStrip_real hB 0
  have hsame : f 0 = 1 := by
    simp only [f,globalJ_zero,J_sq]
    exact div_self (hreg hzero).2
  have he := (globalStrip_open B).eqOn_of_deriv_eq (globalStrip_preconnected B)
    (f:=f) (g:=fun _ : ℂ => (1:ℂ))
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun w hw => by rw [(hd w hw).deriv,deriv_const]) hzero hsame hz
  exact (div_eq_iff (hreg hz).2).mp he |>.trans (one_mul _)

theorem globalJ_real (k : ℝ) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) (x : ℝ) :
    globalJ k n x = J k n x := by
  let f := fun t : ℝ => globalJ k n (t:ℂ)/J k n (t:ℂ)
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hJ := J_analytic k n (jacDomain_real k n t)
    have h' : deriv (J k n) t = jacLogDerivative k n t * J k n t := by
      have hh := J_deriv_identity k n (jacDomain_real k n t)
      calc
        _ = H1 k n t * H2 k n t / J k n t :=
          (eq_div_iff (J_ne k n (jacDomain_real k n t))).mpr (by rw [mul_comm]; exact hh)
        _ = _ := by
          unfold jacLogDerivative
          rw [← J_sq k n t]
          field_simp [J_ne k n (jacDomain_real k n t)]; ring
    have h := ((globalJ_deriv k n hB hreg (globalStrip_real hB t)).div
      (hJ.differentiableAt.hasDerivAt) (J_ne k n (jacDomain_real k n t))).comp_ofReal
    apply h.congr_deriv
    rw [h']
    ring
  have hf0 : f 0 = 1 := by
    change globalJ k n 0 / J k n 0 = 1
    rw [globalJ_zero]; exact div_self (J_ne k n (jacDomain_real k n 0))
  have hf := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (f:=f) (g:=fun _ : ℝ => (1:ℂ))
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun t _ => by rw [(hd t).deriv,deriv_const]) (mem_univ 0) hf0 (mem_univ x)
  exact (div_eq_iff (J_ne k n (jacDomain_real k n x))).mp hf |>.trans (one_mul _)

theorem globalJ_even (k : ℝ) (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hreg : globalStrip B ⊆ regular k n) {z : ℂ} (hz : z ∈ globalStrip B) :
    globalJ k n (-z) = globalJ k n z := by
  let f := fun w => globalJ k n (-w) / globalJ k n w
  have hd (w : ℂ) (hw : w ∈ globalStrip B) : HasDerivAt f 0 w := by
    have hw' : -w ∈ globalStrip B := by simpa [globalStrip] using hw
    have hn := (globalJ_deriv k n hB hreg hw').comp w (hasDerivAt_neg w)
    have h := hn.div (globalJ_deriv k n hB hreg hw) (globalJ_ne k n w)
    apply h.congr_deriv
    unfold jacLogDerivative
    rw [H1_odd,H2_even,S_even]
    simp only [Function.comp_apply]
    ring
  have hzero : (0:ℂ) ∈ globalStrip B := by simpa using globalStrip_real hB 0
  have hsame : f 0 = 1 := by simp [f,globalJ_ne]
  have he := (globalStrip_open B).eqOn_of_deriv_eq (globalStrip_preconnected B)
    (f:=f) (g:=fun _ : ℂ => (1:ℂ))
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun w hw => by rw [(hd w hw).deriv,deriv_const]) hzero hsame hz
  exact (div_eq_iff (globalJ_ne k n z)).mp he |>.trans (one_mul _)

end M15.Normalized.ComplexGeometry
