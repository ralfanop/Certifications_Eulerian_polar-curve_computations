import Mathlib
noncomputable section
namespace Manuscript17.Dec16CalibrationGeometry
open Set MeasureTheory
/-! Proposition prop:m17-pi-planar, Theorem thm:m17-pi-modular and
Proposition prop:m17-fourier-normalisation. Actual two-axis minimisation
on a zero set and weighted-form estimates for the constant-area path.
The disk Fourier transform, Faber--Krahn, Hersch, and min-max spectral
continuity are external inputs. This module does not identify the
full Laplace domains or prove smooth neck construction. -/
def imageSq (a b : ℝ) (v : ℝ × ℝ) := (v.1/a)^2+(v.2/b)^2
def radiusSq (v : ℝ × ℝ) := v.1^2+v.2^2
def cal (A root gap : ℝ) := Real.sqrt (Real.pi*A)/root*gap

theorem ellipse_axis_bound (a b : ℝ) (hb : 0<b) (hab : b≤a) (v : ℝ × ℝ) :
    radiusSq v/a^2 ≤ imageSq a b v := by
  have ha : 0<a := hb.trans_le hab
  have hs : b^2≤a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha.le hb.le)]
  unfold radiusSq imageSq
  rw [add_div,div_pow,div_pow]
  exact add_le_add (le_refl _) (div_le_div_of_nonneg_left (sq_nonneg v.2) (sq_pos_of_ne_zero hb.ne') hs)

theorem ellipse_axis_attains (a b gap : ℝ) :
    imageSq a b (gap,0)=gap^2/a^2 := by simp [imageSq,div_pow]

theorem ellipse_zero_min (S : Set (ℝ × ℝ)) (a b gap : ℝ)
    (hb : 0<b) (hab : b≤a)
    (hmin : ∀ v ∈ S, gap^2≤radiusSq v) (haxis : (gap,0)∈S) :
    IsLeast (imageSq a b '' S) (gap^2/a^2) := by
  constructor
  · exact ⟨(gap,0),haxis,ellipse_axis_attains a b gap⟩
  · rintro y ⟨v,hv,rfl⟩
    have ha : 0<a := hb.trans_le hab
    exact (div_le_div_of_nonneg_right (hmin v hv) (sq_nonneg a)).trans (ellipse_axis_bound a b hb hab v)

theorem ellipse_gap (S : Set (ℝ × ℝ)) (a b gap : ℝ)
    (hb : 0<b) (hab : b≤a) (hg : 0≤gap)
    (hmin : ∀ v ∈ S, gap^2≤radiusSq v) (haxis : (gap,0)∈S) :
    IsLeast ((fun v => Real.sqrt (imageSq a b v)) '' S) (gap/a) := by
  have ha : 0<a := hb.trans_le hab
  have h := ellipse_zero_min S a b gap hb hab hmin haxis
  constructor
  · refine ⟨(gap,0),haxis,?_⟩
    change Real.sqrt (imageSq a b (gap,0)) = gap/a
    rw [ellipse_axis_attains,← div_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg hg ha.le)]
  · rintro y ⟨v,hv,rfl⟩
    have hle := Real.sqrt_le_sqrt (h.2 ⟨v,hv,rfl⟩)
    simpa [← div_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg hg ha.le)] using hle

theorem ellipse_calibration (a b root : ℝ) (ha : 0<a) (hb : 0<b) (hr : 0<root) :
    cal (Real.pi*a*b) root (root/a)=Real.pi*Real.sqrt (b/a) := by
  unfold cal
  have hp := Real.pi_pos
  have h : Real.pi*(Real.pi*a*b)=Real.pi^2*(a*b) := by ring
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos hp]
  have h' : a*b=a^2*(b/a) := by field_simp [ha.ne'] <;> ring
  rw [h',Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos ha]
  field_simp [hr.ne',ha.ne'] <;> ring

theorem ellipse_strict_deficit (a b : ℝ) (hb : 0<b) (hab : b<a) :
    Real.pi*Real.sqrt (b/a)<Real.pi := by
  have ha := hb.trans hab
  have hh : b/a<1 := (div_lt_iff₀ ha).2 (by simpa using hab)
  have hs := Real.sqrt_lt_sqrt (div_nonneg hb.le ha.le) hh
  simpa using mul_lt_mul_of_pos_left hs Real.pi_pos

theorem ellipse_calibration_pos (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    0<Real.pi*Real.sqrt (b/a) := mul_pos Real.pi_pos (Real.sqrt_pos.2 (div_pos hb ha))

theorem square_gap_calibration (d root : ℝ) (hd : 0<d) (hr : 0<root) :
    cal (d^2) root (2*Real.pi/d)=2*Real.pi*Real.sqrt Real.pi/root := by
  unfold cal
  rw [mul_comm Real.pi (d^2),Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq_eq_abs,abs_of_pos hd]
  field_simp [hd.ne',hr.ne'] <;> ring

theorem square_fourier_strict (root : ℝ) (hr : 2*Real.sqrt Real.pi<root) :
    2*Real.pi*Real.sqrt Real.pi/root<Real.pi := by
  have hp := Real.pi_pos
  have hroot : 0<root := lt_of_le_of_lt (by positivity : 0≤2*Real.sqrt Real.pi) hr
  apply (div_lt_iff₀ hroot).2
  nlinarith [mul_lt_mul_of_pos_left hr hp]

theorem square_dirichlet_strict (root : ℝ) (hr : 0<root) (h : root<Real.sqrt (2*Real.pi)) :
    Real.pi*Real.sqrt (2*Real.pi)/root>Real.pi := by
  apply (lt_div_iff₀ hr).2
  exact mul_lt_mul_of_pos_left h Real.pi_pos

theorem opposite_square_calibrations (rootD rootF : ℝ)
    (hd : 0<rootD) (hd' : rootD<Real.sqrt (2*Real.pi))
    (hf : 2*Real.sqrt Real.pi<rootF) :
    2*Real.pi*Real.sqrt Real.pi/rootF<Real.pi ∧
      Real.pi<Real.pi*Real.sqrt (2*Real.pi)/rootD :=
  ⟨square_fourier_strict rootF hf,square_dirichlet_strict rootD hd hd'⟩

def wPath (t w : ℝ) := (1-t)+t*w

theorem path_endpoints (w : ℝ) : wPath 0 w=1 ∧ wPath 1 w=w := by simp [wPath]
theorem path_weight_lower (t w c : ℝ) (ht : 0≤t) (ht' : t≤1)
    (hc : c≤1) (hw : c≤w) : c≤wPath t w := by
  unfold wPath
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hc),mul_nonneg ht (sub_nonneg.mpr hw)]
theorem path_weight_upper (t w C : ℝ) (ht : 0≤t) (ht' : t≤1)
    (hC : 1≤C) (hw : w≤C) : wPath t w≤C := by
  unfold wPath
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hC),mul_nonneg ht (sub_nonneg.mpr hw)]
theorem path_weight_difference (t u w : ℝ) : wPath t w-wPath u w=(t-u)*(w-1) := by unfold wPath; ring
theorem path_weight_uniform (t u w M : ℝ) (h : |w-1|≤M) :
    |wPath t w-wPath u w| ≤ |t-u| * M := by
  rw [path_weight_difference,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem constant_area_path {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : α→ℝ) (t A : ℝ) (h1 : Integrable (fun _ : α => (1:ℝ)) μ)
    (hw : Integrable w μ)
    (hA : ∫ _ : α, (1:ℝ) ∂μ=A) (hAw : ∫ x,w x ∂μ=A) :
    ∫ x,wPath t (w x) ∂μ=A := by
  unfold wPath
  have he : (fun x : α => 1-t+t*w x)=(fun x => (1-t)*(1:ℝ)+t*w x) := by funext x; ring
  rw [show (fun x : α => 1-t+t*w x)=(fun x => (1-t)*(1:ℝ)+t*w x) from he]
  rw [integral_add (h1.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul,hA,hAw]
  ring

theorem weighted_form_difference (t u w f : ℝ) :
    wPath t w*f^2-wPath u w*f^2=(t-u)*(w-1)*f^2 := by unfold wPath; ring
theorem weighted_form_pointwise_bound (t u w f M : ℝ) (h : |w-1|≤M) :
    |wPath t w*f^2-wPath u w*f^2| ≤ |t-u| * M*f^2 := by
  rw [weighted_form_difference,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg f)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (sq_nonneg _)

theorem weighted_norm_comparison (N Nu c E : ℝ) (hc : 0<c)
    (hN : 0≤N) (hu : c*N≤Nu) (hE : 0≤E) : E*N≤(E/c)*Nu := by
  have h : N ≤ Nu/c := (le_div_iff₀ hc).2 (by simpa [mul_comm] using hu)
  calc
    E*N ≤ E*(Nu/c) := mul_le_mul_of_nonneg_left h hE
    _ = (E/c)*Nu := by ring

theorem weighted_relative_lower (N Nt Nu E : ℝ) (h : |Nt-Nu|≤E*Nu) :
    (1-E)*Nu≤Nt := by
  have hh := (abs_le.mp h).1
  linarith
theorem weighted_relative_upper (N Nt Nu E : ℝ) (h : |Nt-Nu|≤E*Nu) :
    Nt≤(1+E)*Nu := by
  have hh := (abs_le.mp h).2
  linarith
theorem rayleigh_lower (D Nt Nu E : ℝ) (hD : 0≤D) (ht : 0<Nt) (hu : 0<Nu)
    (hE : 0≤E) (h : Nt≤(1+E)*Nu) :
    (D/Nu)/(1+E)≤D/Nt := by
  have hp : 0<1+E := by linarith
  rw [div_div, mul_comm Nu]
  exact div_le_div_of_nonneg_left hD ht h

theorem rayleigh_upper (D Nt Nu E : ℝ) (hD : 0≤D) (ht : 0<Nt) (hu : 0<Nu)
    (hE : E<1) (h : (1-E)*Nu≤Nt) :
    D/Nt≤(D/Nu)/(1-E) := by
  have hp : 0<1-E := by linarith
  rw [div_div,mul_comm Nu]
  exact div_le_div_of_nonneg_left hD (mul_pos hp hu) h

theorem neck_rayleigh_target (T E N : ℝ) (hT : 4<T) (hN : Real.pi/2<N)
    (hE : E≤4*Real.pi/T) :
    E/N<2 := by
  have hp := Real.pi_pos
  have hn : 0<N := by linarith
  have ht : 0<T := by linarith
  have hh : 4*Real.pi/T<Real.pi := by
    apply (div_lt_iff₀ ht).2
    nlinarith [mul_pos hp (sub_pos.mpr hT)]
  apply (div_lt_iff₀ hn).2
  linarith
#print axioms ellipse_axis_bound
#print axioms ellipse_axis_attains
#print axioms ellipse_zero_min
#print axioms ellipse_gap
#print axioms ellipse_calibration
#print axioms ellipse_strict_deficit
#print axioms ellipse_calibration_pos
#print axioms square_gap_calibration
#print axioms square_fourier_strict
#print axioms square_dirichlet_strict
#print axioms opposite_square_calibrations
#print axioms path_endpoints
#print axioms path_weight_lower
#print axioms path_weight_upper
#print axioms path_weight_difference
#print axioms path_weight_uniform
#print axioms constant_area_path
#print axioms weighted_form_difference
#print axioms weighted_form_pointwise_bound
#print axioms weighted_norm_comparison
#print axioms weighted_relative_lower
#print axioms weighted_relative_upper
#print axioms rayleigh_lower
#print axioms rayleigh_upper
#print axioms neck_rayleigh_target
end Manuscript17.Dec16CalibrationGeometry
