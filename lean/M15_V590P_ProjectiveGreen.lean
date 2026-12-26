import M15_V590P_ParityBasis

/-! An exact decomposition of the continued Green function into an
entire energy-dependent core and two scalar boundary impedances.
Common factors of the two Jost Cauchy components cancel identically. -/
noncomputable section
set_option maxHeartbeats 950000
open Set Complex Topology Filter
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def impedance (ζ : ℂ) := g.centerB c ζ/g.centerA c ζ
def admittance (ζ : ℂ) := g.centerA c ζ/g.centerB c ζ

theorem impedance_meromorphic : MeromorphicOn (g.impedance c) univ :=
  (g.centerB_analytic c).meromorphicOn.div (g.centerA_analytic c).meromorphicOn
theorem admittance_meromorphic : MeromorphicOn (g.admittance c) univ :=
  (g.centerA_analytic c).meromorphicOn.div (g.centerB_analytic c).meromorphicOn

theorem center_ne_of_W {ζ : ℂ} (h : g.W c ζ ≠ 0) :
    g.centerA c ζ ≠ 0 ∧ g.centerB c ζ ≠ 0 := by
  rw [g.W_center] at h
  exact ⟨fun he => h (by rw [he,mul_zero,zero_mul]),fun he => h (by rw [he,mul_zero])⟩

theorem A_no_zero_germ (ζ : ℂ) : ¬ ∀ᶠ w in 𝓝 ζ, g.centerA c w=0 := by
  intro h
  apply g.W_no_zero_germ c ζ
  filter_upwards [h] with w hw
  rw [g.W_center,hw,mul_zero,zero_mul]

theorem B_no_zero_germ (ζ : ℂ) : ¬ ∀ᶠ w in 𝓝 ζ, g.centerB c w=0 := by
  intro h
  apply g.W_no_zero_germ c ζ
  filter_upwards [h] with w hw
  rw [g.W_center,hw,mul_zero]

theorem impedance_mul_admittance {ζ : ℂ} (h : g.W c ζ ≠ 0) :
    g.impedance c ζ*g.admittance c ζ=1 := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c h
  unfold impedance admittance
  field_simp

def crossCore (e : ℂ) (x y : ℝ) :=
  -(g.evenBasis c e (min x y)*g.oddBasis c e (max x y)-
    g.oddBasis c e (min x y)*g.evenBasis c e (max x y))/2

def evenCore (e : ℂ) (x y : ℝ) :=
  -(g.evenBasis c e x*g.evenBasis c e y)/2

def oddCore (e : ℂ) (x y : ℝ) :=
  g.oddBasis c e x*g.oddBasis c e y/2

theorem crossCore_analytic (x y : ℝ) :
    AnalyticOnNhd ℂ (fun e => g.crossCore c e x y) univ :=
  fun e he => (((g.evenBasis_analytic c (min x y) e he).mul (g.oddBasis_analytic c (max x y) e he)).sub
    ((g.oddBasis_analytic c (min x y) e he).mul (g.evenBasis_analytic c (max x y) e he))).neg.div analyticAt_const (by norm_num)

theorem evenCore_analytic (x y : ℝ) :
    AnalyticOnNhd ℂ (fun e => g.evenCore c e x y) univ :=
  fun e he => ((g.evenBasis_analytic c x e he).mul (g.evenBasis_analytic c y e he)).neg.div analyticAt_const (by norm_num)

theorem oddCore_analytic (x y : ℝ) :
    AnalyticOnNhd ℂ (fun e => g.oddCore c e x y) univ :=
  fun e he => ((g.oddBasis_analytic c x e he).mul (g.oddBasis_analytic c y e he)).div analyticAt_const (by norm_num)

theorem minmax_mul (f : ℝ → ℂ) (x y : ℝ) :
    f (min x y)*f (max x y) = f x*f y := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm]

theorem projective_green {ζ : ℂ} (h : g.W c ζ ≠ 0) (x y : ℝ) :
    g.green c x y ζ = g.crossCore c (energy ζ) x y +
      g.admittance c ζ*g.evenCore c (energy ζ) x y +
      g.impedance c ζ*g.oddCore c (energy ζ) x y := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c h
  rw [green,numerator,g.left_basis_expansion,g.right_basis_expansion,g.W_center]
  unfold crossCore evenCore oddCore impedance admittance
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy,max_eq_right hxy]
    field_simp [ha,hb]; ring
  · rw [min_eq_right hyx,max_eq_left hyx]
    field_simp [ha,hb]; ring

theorem green_center {ζ : ℂ} (h : g.W c ζ ≠ 0) :
    g.green c 0 0 ζ = -g.admittance c ζ/2 := by
  rw [g.projective_green c h]
  simp [crossCore,evenCore,oddCore,g.evenBasis_zero,g.oddBasis_zero]
  ring

theorem common_factor_impedance (a b u : ℂ) (hu : u ≠ 0) :
    (u*b)/(u*a)=b/a := by
  by_cases ha : a=0
  · simp [ha]
  field_simp; ring

theorem normalized_green_invariant (a b f h u : ℂ) (hu : u ≠ 0) :
    -(u*f*(u*h))/(2*(u*a)*(u*b)) = -(f*h)/(2*a*b) := by
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  field_simp; ring

theorem projective_ratio_iff {a b A B : ℂ} (ha : a≠0) (hA : A≠0) :
    b/a=B/A ↔ a*B=A*b := by
  constructor <;> intro h
  · have he := (div_eq_div_iff ha hA).mp h
    linear_combination -he
  · apply (div_eq_div_iff ha hA).mpr
    linear_combination -h

theorem projective_admittance_iff {a b A B : ℂ} (hb : b≠0) (hB : B≠0) :
    a/b=A/B ↔ a*B=A*b :=
  div_eq_div_iff hb hB

theorem projective_green_iff {ζ η : ℂ} (hq : Complex.exp ζ=Complex.exp η)
    (hz : g.W c ζ ≠ 0) (hη : g.W c η ≠ 0) :
    (∀ x y : ℝ, g.green c x y ζ=g.green c x y η) ↔
    g.centerA c ζ*g.centerB c η=g.centerA c η*g.centerB c ζ := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hz
  obtain ⟨hA,hB⟩ := g.center_ne_of_W c hη
  constructor
  · intro h
    have hc := h 0 0
    rw [g.green_center c hz,g.green_center c hη] at hc
    have he : g.admittance c ζ=g.admittance c η := by linear_combination -2*hc
    exact (projective_admittance_iff hb hB).mp he
  · intro h x y
    have hi : g.impedance c ζ=g.impedance c η := (projective_ratio_iff ha hA).mpr h
    have hj : g.admittance c ζ=g.admittance c η := (projective_admittance_iff hb hB).mpr h
    rw [g.projective_green c hz,g.projective_green c hη,hi,hj,energy,hq]
    rfl

end M15.Normalized.ComplexGeometry.LogGeometry
