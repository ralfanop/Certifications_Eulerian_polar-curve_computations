import M15_V607S_StableDyadic

/-! Absolute (not envelope-normalized) geometric convergence on the
whole regular logarithmic cover, with fixed starting degrees and a common
refinement index. The energy-polynomial degree starts from a separate
certificate on the initial pair. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def dyadicA (R : ℝ) (ζ : ℂ) (m : ℕ) : ℂ :=
  g.resummedA c ζ (g.dyadicSeedOrder c R ζ+m)
def dyadicB (R : ℝ) (ζ : ℂ) (m : ℕ) : ℂ :=
  g.resummedB c ζ (g.dyadicSeedOrder c R ζ+m)

theorem dyadicPair_accuracy (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0) (m : ℕ) :
    let a := g.dyadicA c R ζ m
    let b := g.dyadicB c R ζ m
    a≠0 ∧ b≠0 ∧
      ‖g.impedance c ζ-b/a‖≤(1/2:ℝ)^m/(2*(1+4*g.coreCauchyEnvelope c R)) ∧
      ‖g.admittance c ζ-a/b‖≤(1/2:ℝ)^m/(2*(1+4*g.coreCauchyEnvelope c R)) :=
  g.dyadicSeed_refine c R ζ _ m (g.dyadicSeedOrder_certified c R ζ hw)

theorem dyadicPair_denominator (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0) :
    let d := computedDenominator (g.dyadicA c R ζ 0) (g.dyadicB c R ζ 0)
    0<d ∧ ∀ m : ℕ, d/2≤‖g.dyadicA c R ζ m‖ ∧ d/2≤‖g.dyadicB c R ζ m‖ := by
  let N := g.dyadicSeedOrder c R ζ
  let a := g.resummedA c ζ N
  let b := g.resummedB c ζ N
  let d := computedDenominator a b
  let E := g.resummedPairError c ζ N
  obtain ⟨hd,hs,hc⟩ := g.dyadicSeedOrder_certified c R ζ hw
  change 0<d at hd
  change 4*E≤d/2 at hs
  have hE := g.resummedPairError_nonneg c ζ N
  change 0<d ∧ _
  refine ⟨hd,fun m => ?_⟩
  have hu : (1/2:ℝ)^m≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have heu : E*(1/2:ℝ)^m≤E := by simpa using mul_le_mul_of_nonneg_left hu hE
  obtain ⟨ha,hb⟩ := g.resummedPair_error c ζ N
  obtain ⟨ha',hb'⟩ := g.resummedPair_error c ζ (N+m)
  rw [g.resummedPairError_add] at ha' hb'
  have H (x X y : ℂ) (hx : d≤‖x‖) (hX : ‖X-x‖≤E)
      (hy : ‖X-y‖≤E*(1/2:ℝ)^m) : d/2≤‖y‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub x X 0
    rw [sub_zero,sub_zero,norm_sub_rev x X] at h
    have h' := norm_sub_le_norm_sub_add_norm_sub X y 0
    rw [sub_zero,sub_zero] at h'
    linarith
  exact ⟨H a _ _ (computedDenominator_le_left a b) ha ha',
    H b _ _ (computedDenominator_le_right a b) hb hb'⟩

theorem dyadicPair_ratioMagnitude (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0) (m : ℕ) :
    let a := g.dyadicA c R ζ m
    let b := g.dyadicB c R ζ m
    let a₀ := g.dyadicA c R ζ 0
    let b₀ := g.dyadicB c R ζ 0
    1+‖a/b‖+‖b/a‖≤3*(1+‖a₀/b₀‖+‖b₀/a₀‖) := by
  dsimp only
  let S := 1+4*g.coreCauchyEnvelope c R
  have hS : 1≤S := by dsimp [S]; linarith [g.coreCauchyEnvelope_pos c R]
  have hSpos : 0<S := zero_lt_one.trans_le hS
  have hP : (1/2:ℝ)^m≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨_,_,hi,hj⟩ := g.dyadicPair_accuracy c R ζ hw m
  obtain ⟨_,_,hi₀,hj₀⟩ := g.dyadicPair_accuracy c R ζ hw 0
  have hbnd : (1/2:ℝ)^m/(2*S)≤1/2 := by
    refine (div_le_div_of_nonneg_right hP (by positivity)).trans ?_
    exact (div_le_iff₀ (by positivity : 0<2*S)).mpr (by
      simpa only [show (1/2:ℝ)*(2*S)=S by ring] using hS)
  have hbnd₀ : (1/2:ℝ)^0/(2*S)≤1/2 := by
    rw [pow_zero]
    exact (div_le_iff₀ (by positivity : 0<2*S)).mpr (by
      simpa only [show (1/2:ℝ)*(2*S)=S by ring] using hS)
  have H (x y z : ℂ) (hx : ‖z-x‖≤1/2) (hy : ‖z-y‖≤1/2) : ‖x‖≤‖y‖+1 := by
    have h := norm_sub_le_norm_sub_add_norm_sub x z 0
    rw [sub_zero,sub_zero,norm_sub_rev x z] at h
    have h' := norm_sub_le_norm_sub_add_norm_sub z y 0
    rw [sub_zero,sub_zero] at h'
    linarith
  have h1 := H _ _ _ (hi.trans hbnd) (hi₀.trans hbnd₀)
  have h2 := H _ _ _ (hj.trans hbnd) (hj₀.trans hbnd₀)
  linarith [norm_nonneg (g.dyadicA c R ζ 0/g.dyadicB c R ζ 0),
    norm_nonneg (g.dyadicB c R ζ 0/g.dyadicA c R ζ 0)]

def dyadicCoreSeed (R : ℝ) (ζ : ℂ) : ℕ :=
  g.coreResummedOrder c R (g.dyadicA c R ζ 0) (g.dyadicB c R ζ 0) (1/6)

def dyadicOp (R : ℝ) (ζ : ℂ) (m : ℕ) : g.CoreOp c R :=
  g.corePolynomial c R (energy ζ) (g.dyadicA c R ζ m) (g.dyadicB c R ζ m)
    (g.dyadicCoreSeed c R ζ+m)

theorem dyadic_projective_error (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (hw : g.W c ζ≠0) (m : ℕ) :
    ‖g.projectiveOp c R ζ-
      g.finitePartProjectiveOp c R (energy ζ) (g.dyadicA c R ζ m) (g.dyadicB c R ζ m)‖
      ≤(1/2:ℝ)^m/2 := by
  let e := energy ζ
  let a := g.dyadicA c R ζ m
  let b := g.dyadicB c R ζ m
  let S := 1+4*g.coreCauchyEnvelope c R
  let u := (1/2:ℝ)^m
  have hS : 0<S := by dsimp [S]; have := g.coreCauchyEnvelope_pos c R; positivity
  obtain ⟨_,_,hi,hj⟩ := g.dyadicPair_accuracy c R ζ hw m
  change ‖g.impedance c ζ-b/a‖≤u/(2*S) at hi
  change ‖g.admittance c ζ-a/b‖≤u/(2*S) at hj
  unfold projectiveOp finitePartProjectiveOp
  rw [show g.crossOp c R e+g.admittance c ζ • g.evenOp c R e+g.impedance c ζ • g.oddOp c R e-
    (g.crossOp c R e+(a/b) • g.evenOp c R e+(b/a) • g.oddOp c R e)=
    (g.admittance c ζ-a/b) • g.evenOp c R e+(g.impedance c ζ-b/a) • g.oddOp c R e by
      simp only [sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (ContinuousLinearMap.opNorm_smul_le _ _) (ContinuousLinearMap.opNorm_smul_le _ _)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))).trans ?_
  rw [← mul_add]
  have hs := g.resummedCoreScale_envelope c R hR he
  have hsum : ‖g.evenOp c R e‖+‖g.oddOp c R e‖≤S := by
    change 1+‖g.evenOp c R e‖+‖g.oddOp c R e‖≤S at hs
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (by dsimp [u]; positivity)).trans_eq (by
    change u/(2*S)*S=u/2
    field_simp [hS.ne'] <;> ring)

theorem dyadic_core_error (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (hw : g.W c ζ≠0) (m : ℕ) :
    ‖g.finitePartProjectiveOp c R (energy ζ) (g.dyadicA c R ζ m) (g.dyadicB c R ζ m)-
      g.dyadicOp c R ζ m‖≤(1/2:ℝ)^m/2 := by
  let a := g.dyadicA c R ζ m
  let b := g.dyadicB c R ζ m
  let a₀ := g.dyadicA c R ζ 0
  let b₀ := g.dyadicB c R ζ 0
  let L := g.dyadicCoreSeed c R ζ
  let H := g.coreCauchyEnvelope c R
  let u := (1/2:ℝ)^m
  have hH := g.coreCauchyEnvelope_pos c R
  have hu : 0≤u := by dsimp [u]; positivity
  have hs : g.corePolynomialError c R a₀ b₀ L≤1/6 :=
    g.coreResummedOrder_certified c R a₀ b₀ (by norm_num)
  have hb := g.dyadicPair_ratioMagnitude c R ζ hw m
  change 1+‖a/b‖+‖b/a‖≤3*(1+‖a₀/b₀‖+‖b₀/a₀‖) at hb
  unfold dyadicOp
  refine (g.corePolynomial_error c R hR he a b (L+m)).trans ?_
  unfold corePolynomialError at hs ⊢
  rw [pow_add]
  change 2*H*((1/2:ℝ)^L*u)*(1+‖a/b‖+‖b/a‖)≤u/2
  calc
    _ ≤ 2*H*((1/2:ℝ)^L*u)*(3*(1+‖a₀/b₀‖+‖b₀/a₀‖)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 3*u*(2*H*(1/2:ℝ)^L*(1+‖a₀/b₀‖+‖b₀/a₀‖)) := by ring
    _ ≤ 3*u*(1/6) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem dyadic_operator_accuracy (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (hw : g.W c ζ≠0) (m : ℕ) :
    ‖g.projectiveOp c R ζ-g.dyadicOp c R ζ m‖≤(1/2:ℝ)^m :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (g.dyadic_projective_error c R hR ζ he hw m)
      (g.dyadic_core_error c R hR ζ he hw m)).trans_eq (by ring))

/-- One common refinement order for all integer windings. No normalization
of the scalar or operator errors and no uniform lower bound on the true
denominators are required. The initial degrees depend on the point. -/
theorem all_regular_sheets_dyadic_accuracy (R : ℝ) (hR : 0<R) (ζ : ℂ)
    (he : ‖energy ζ‖≤R/4) (m : ℕ) :
    ∀ j : ℤ, g.W c (deck j ζ)≠0 →
      let w := deck j ζ
      let a := g.dyadicA c R w m
      let b := g.dyadicB c R w m
      a≠0 ∧ b≠0 ∧ ‖g.impedance c w-b/a‖≤(1/2:ℝ)^m ∧
      ‖g.admittance c w-a/b‖≤(1/2:ℝ)^m ∧
      ‖g.projectiveOp c R w-g.dyadicOp c R w m‖≤(1/2:ℝ)^m := by
  intro j hw
  have he' : ‖energy (deck j ζ)‖≤R/4 := by simpa only [energy,deck_exp] using he
  obtain ⟨ha,hb,hi,hj⟩ := g.dyadicPair_accuracy c R (deck j ζ) hw m
  have hscale : 1≤2*(1+4*g.coreCauchyEnvelope c R) := by linarith [g.coreCauchyEnvelope_pos c R]
  have h := div_le_self (show 0≤(1/2:ℝ)^m by positivity) hscale
  exact ⟨ha,hb,hi.trans h,hj.trans h,g.dyadic_operator_accuracy c R hR _ he' hw m⟩

end M15.Normalized.ComplexGeometry.LogGeometry
