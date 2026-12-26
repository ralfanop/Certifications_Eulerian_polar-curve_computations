import M15_Jost540_NormalizedPotential
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv

/-! Exact holomorphic generator and complex geometric coefficients.
The physical proper-distance coordinate is not identified with the
generator coordinate: its Jacobian is separately continued. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def sinhc : ℂ → ℂ := dslope Complex.sinh 0

theorem sinhc_entire : Differentiable ℂ sinhc := by
  have h : DifferentiableOn ℂ sinhc (univ : Set ℂ) :=
    (Complex.differentiableOn_dslope (by simp : (univ : Set ℂ) ∈ 𝓝 (0:ℂ))).2
      (Complex.differentiable_sinh.differentiableOn)
  exact differentiableOn_univ.mp h

theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc, dslope_same, Complex.deriv_sinh]

theorem sinhc_formula {z : ℂ} (hz : z ≠ 0) : sinhc z = Complex.sinh z / z := by
  rw [sinhc, dslope_of_ne _ hz, slope]
  simp [div_eq_mul_inv, mul_comm]

theorem sinhc_real (k u : ℝ) : sinhc ((k*u : ℝ) : ℂ) = (B k u : ℂ) := by
  by_cases h : k*u = 0
  · rw [h, Complex.ofReal_zero, sinhc_zero]
    unfold B
    simp [h]
  · rw [sinhc_formula (by exact_mod_cast h), B_formula k u h]
    push_cast
    simp

def H (k : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  1+(z*sinhc ((k:ℂ)*z)^n)^2/2
def H1 (k : ℝ) (n : ℕ) := deriv (H k n)
def H2 (k : ℝ) (n : ℕ) := deriv (H1 k n)

theorem H_entire (k : ℝ) (n : ℕ) : Differentiable ℂ (H k n) := by
  unfold H
  exact (differentiable_const _).add
    ((differentiable_id.mul ((sinhc_entire.comp (differentiable_id.const_mul (k:ℂ))).pow n)).pow 2 |>.div_const 2)

theorem H_analytic (k : ℝ) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (H k n) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall (H_entire k n))

theorem H1_analytic (k : ℝ) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (H1 k n) z :=
  (H_analytic k n z).deriv

theorem H2_analytic (k : ℝ) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (H2 k n) z :=
  (H1_analytic k n z).deriv

theorem H1_entire (k : ℝ) (n : ℕ) : Differentiable ℂ (H1 k n) :=
  fun z => (H1_analytic k n z).differentiableAt

theorem H2_entire (k : ℝ) (n : ℕ) : Differentiable ℂ (H2 k n) :=
  fun z => (H2_analytic k n z).differentiableAt

theorem H_real (k : ℝ) (n : ℕ) (u : ℝ) : H k n u = (h k n u : ℂ) := by
  unfold H h f A
  rw [← Complex.ofReal_mul, sinhc_real]
  push_cast
  rfl

theorem real_derivative_match {F : ℂ → ℂ} {f : ℝ → ℝ} {u v : ℝ}
    (hF : DifferentiableAt ℂ F (u:ℂ)) (hf : HasDerivAt f v u)
    (he : ∀ t : ℝ, F t = (f t : ℂ)) : deriv F (u:ℂ) = (v:ℂ) := by
  have hc := hF.hasDerivAt.comp_ofReal
  have hr : HasDerivAt (fun t : ℝ => (f t : ℂ)) (v:ℂ) u := by
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hf
  have heq : (fun t : ℝ => F t) = (fun t : ℝ => (f t : ℂ)) := funext he
  rw [heq] at hc
  exact hc.unique hr

theorem H1_real (k : ℝ) (n : ℕ) (u : ℝ) : H1 k n u = (hp k n u : ℂ) :=
  real_derivative_match (H_entire k n u) (h_deriv k n u) (H_real k n)

theorem H2_real (k : ℝ) (n : ℕ) (u : ℝ) : H2 k n u = (hpp k n u : ℂ) :=
  real_derivative_match (H1_entire k n u) (hp_deriv k n u) (H1_real k n)

def S (k : ℝ) (n : ℕ) (z : ℂ) := 1 + H1 k n z ^ 2
def V (k : ℝ) (n : ℕ) (z : ℂ) := H2 k n z / (H k n z * S k n z ^ 2)
def K (k : ℝ) (n : ℕ) (z : ℂ) := 1 / (H k n z ^ 2 * S k n z)
def W (k : ℝ) (n : ℕ) (z : ℂ) := 4*V k n z - 2*K k n z
def P (k : ℝ) (n : ℕ) (c z : ℂ) := V k n z - c*W k n z

def regular (k : ℝ) (n : ℕ) : Set ℂ :=
  {z | H k n z ≠ 0 ∧ S k n z ≠ 0}

theorem S_analytic (k : ℝ) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (S k n) z :=
  analyticAt_const.add ((H1_analytic k n z).pow 2)
theorem S_entire (k : ℝ) (n : ℕ) : Differentiable ℂ (S k n) :=
  fun z => (S_analytic k n z).differentiableAt

theorem S_real (k : ℝ) (n : ℕ) (u : ℝ) : S k n u = ((1+hp k n u^2 : ℝ):ℂ) := by
  simp [S, H1_real]

theorem regular_open (k : ℝ) (n : ℕ) : IsOpen (regular k n) :=
  (isOpen_ne_fun (H_entire k n).continuous continuous_const).inter
    (isOpen_ne_fun (S_entire k n).continuous continuous_const)

theorem real_regular (k : ℝ) (n : ℕ) (u : ℝ) : (u:ℂ) ∈ regular k n := by
  constructor
  · rw [H_real]; exact_mod_cast (h_pos k n u).ne'
  · rw [S_real]; exact_mod_cast (by positivity : (1+hp k n u^2) ≠ 0)

theorem V_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ regular k n) :
    AnalyticAt ℂ (V k n) z :=
  (H2_analytic k n z).div ((H_analytic k n z).mul ((S_analytic k n z).pow 2))
    (mul_ne_zero hz.1 (pow_ne_zero _ hz.2))

theorem K_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ regular k n) :
    AnalyticAt ℂ (K k n) z :=
  analyticAt_const.div (((H_analytic k n z).pow 2).mul (S_analytic k n z))
    (mul_ne_zero (pow_ne_zero _ hz.1) hz.2)

theorem W_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ regular k n) :
    AnalyticAt ℂ (W k n) z :=
  (analyticAt_const.mul (V_analytic k n hz)).sub (analyticAt_const.mul (K_analytic k n hz))

theorem P_analytic (k : ℝ) (n : ℕ) (c : ℂ) {z : ℂ} (hz : z ∈ regular k n) :
    AnalyticAt ℂ (P k n c) z :=
  (V_analytic k n hz).sub (analyticAt_const.mul (W_analytic k n hz))

theorem P_holomorphic (k : ℝ) (n : ℕ) (c : ℂ) :
    DifferentiableOn ℂ (P k n c) (regular k n) :=
  fun _ hz => (P_analytic k n c hz).differentiableAt.differentiableWithinAt

def normalizedH (n : ℕ) := H (scale n) n
def normalizedS (n : ℕ) := S (scale n) n
def normalizedP (n : ℕ) (c : ℂ) := P (scale n) n c

theorem normalizedV_real (n : ℕ) (u : ℝ) :
    V (scale n) n u = ((normalizedGenerator n).v ((normalizedGenerator n).distance u):ℂ) := by
  let g := normalizedGenerator n
  rw [g.v_geometry, g.U_distance]
  have hd : g.D u ^ 4 = (1+hp (scale n) n u^2)^2 := by
    rw [show g.D u^4 = (g.D u^2)^2 by ring, g.D_sq]
    rfl
  change V (scale n) n u = ((hpp (scale n) n u / (h (scale n) n u * g.D u^4) : ℝ):ℂ)
  rw [hd]
  simp [V,H_real,H2_real,S_real]

theorem normalizedK_real (n : ℕ) (u : ℝ) :
    K (scale n) n u = ((normalizedGenerator n).kappa ((normalizedGenerator n).distance u):ℂ) := by
  let g := normalizedGenerator n
  rw [g.kappa_geometry, g.U_distance, g.D_sq]
  change K (scale n) n u = ((1 / (h (scale n) n u^2*(1+hp (scale n) n u^2)) : ℝ):ℂ)
  simp [K,H_real,S_real]

theorem normalizedW_real (n : ℕ) (u : ℝ) :
    W (scale n) n u = ((normalizedGenerator n).W ((normalizedGenerator n).distance u):ℂ) := by
  simp [W, Generator.W, normalizedV_real, normalizedK_real]

theorem normalizedP_real (n : ℕ) (c u : ℝ) :
    normalizedP n c u = ((normalizedGenerator n).potential c ((normalizedGenerator n).distance u):ℂ) := by
  simp [normalizedP,P,Generator.potential,normalizedV_real,normalizedW_real]

theorem normalizedP_at_inverse (n : ℕ) (c x : ℝ) :
    normalizedP n c ((normalizedGenerator n).U x) = ((normalizedGenerator n).potential c x : ℂ) := by
  rw [normalizedP_real, (normalizedGenerator n).distance_U]

end M15.Normalized.ComplexGeometry
