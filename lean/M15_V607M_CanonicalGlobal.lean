import M15_V607M_CanonicalSheetMatching
import M15_V607L_JostFiniteParts

/-! Uniform global scalar and bounded-core operator accuracy on any
prescribed finite collection of actual logarithmic sheets. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def canonicalSheetFamily (j : ℤ) : MovingFamily g c j :=
  Classical.choice (movingFamily_exists g c j)

def sheetTransferA (j : ℤ) (x : ℝ) (s : ℕ) : ℂ :=
  (g.canonicalSheetFamily c j).canonicalTransferA x s

def sheetTransferB (j : ℤ) (x : ℝ) (s : ℕ) : ℂ :=
  (g.canonicalSheetFamily c j).canonicalTransferB x s

theorem finite_canonical_sheet_transfer (S : Finset ℤ) (s : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let e := energy (deck j (g.movingZ x))
      let a := g.movingSheetMomentum c j x
      ‖g.transferA c e d a-g.sheetTransferA c j x s‖≤C/d^(2*s+2) ∧
      ‖g.transferB c e d a-g.sheetTransferB c j x s‖≤C/d^(2*s+2) := by
  have H (j : ℤ) := (g.canonicalSheetFamily c j).canonical_sheet_transfer_accuracy s
  choose C hC h using H
  let D := ∑ j∈S,C j
  have hD : 0≤D := Finset.sum_nonneg (fun j _ => hC j)
  refine ⟨D,hD,?_⟩
  have hu := finite_eventually_uniform S _ (fun j _ => h j)
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with x hx hx1
  intro j hj
  have hd := g.movingD_pos (zero_lt_one.trans_le hx1)
  have hCD : C j≤D := Finset.single_le_sum (fun i _ => hC i) hj
  obtain ⟨hA,hB⟩ := hx j hj
  exact ⟨hA.trans (div_le_div_of_nonneg_right hCD (by positivity)),
    hB.trans (div_le_div_of_nonneg_right hCD (by positivity))⟩

theorem finite_sheet_transfer_upper (S : Finset ℤ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let e := energy (deck j (g.movingZ x))
      let a := g.movingSheetMomentum c j x
      ‖g.transferA c e d a‖≤C ∧ ‖g.transferB c e d a‖≤C := by
  obtain ⟨K,hK,hF⟩ := g.innerFrame_uniform c
  let L := 4*Real.cosh 1
  refine ⟨2*L*Real.exp K,by dsimp [L]; positivity,?_⟩
  have h := finite_eventually_uniform S _ (fun j _ => (g.canonicalSheetFamily c j).movingSheetMomentum_bound)
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (1:ℝ))] with x hx hx1 hd
  intro j hj
  dsimp only
  let d := g.generator.distance x
  let r := ((1/d:ℝ):ℂ)
  let a := g.movingSheetMomentum c j x
  change 1≤d at hd
  have hd0 := zero_lt_one.trans_le hd
  have he : energy (deck j (g.movingZ x))=-r^2 := g.energy_moving_sheet (zero_lt_one.trans_le hx1) j
  have hr : ‖r‖*d≤1 := by
    change ‖((1/d:ℝ):ℂ)‖*d≤1
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    field_simp [hd0.ne']
  have ha : ‖normalizedOutgoingFrame d a‖≤L := by
    rw [normalizedOutgoingFrame,regularFrame_real (by positivity : (1/d:ℝ)≠0)]
    refine (freeFrame_matching_bound hd 1 a).trans ?_
    have H := mul_le_mul_of_nonneg_left (hx j hj) hd0.le
    change d*‖a‖≤d*(3/d) at H
    rw [show d*(3/d)=3 by field_simp] at H
    rw [norm_one]
    dsimp [L]
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith : 1+d*‖a‖≤4) (Real.cosh_pos _).le
  have hO : ‖g.innerFrame c (0,1) r d‖≤Real.exp K := by
    simpa [Prod.norm_def] using (hF (0,1) r d hd0.le hr).1 d ⟨hd0.le,le_rfl⟩
  have hE : ‖g.innerFrame c (1,0) r d‖≤Real.exp K := by
    simpa [Prod.norm_def] using (hF (1,0) r d hd0.le hr).1 d ⟨hd0.le,le_rfl⟩
  rw [he,g.transferA_regularFrame,g.transferB_regularFrame]
  exact ⟨(frameDet_norm_bound _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      hO (norm_nonneg _) (by positivity)),
    (frameDet_norm_bound _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num))
      ha (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩

/-- The actual global ratios and bounded-core projective resolvent admit
arbitrary radial accuracy using the deterministic spatial scheme and
the genuine outgoing connector, uniformly on a finite sheet family. -/
theorem canonical_sheet_global_accuracy (S : Finset ℤ) (R : ℝ) (hR : 0<R) (s : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let ζ := deck j (g.movingZ x)
      let A := g.sheetTransferA c j x (s+1)
      let B := g.sheetTransferB c j x (s+1)
      A≠0 ∧ B≠0 ∧
      ‖g.impedance c ζ-B/A‖≤C/d^(2*s+2) ∧
      ‖g.admittance c ζ-A/B‖≤C/d^(2*s+2) ∧
      ‖g.projectiveOp c R ζ-g.finitePartProjectiveOp c R (energy ζ) A B‖≤C/d^(2*s+2) := by
  obtain ⟨D,hD,herr⟩ := g.finite_canonical_sheet_transfer c S (s+1)
  obtain ⟨L,hL,hupper⟩ := g.finite_sheet_transfer_upper c S
  obtain ⟨δ,M,hδ,hM,hstab⟩ := g.finitePart_global_stability c S R hR
  let K := 2*D/δ+2*L*D/δ^2
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K+2*M*K,by positivity,?_⟩
  filter_upwards [herr,hupper,hstab,
    (real_distance_atTop g.hk n).eventually (eventually_ge_atTop (max 1 (2*D/δ+1)))] with x hx hu hs hd
  intro j hj
  dsimp only
  let d := g.generator.distance x
  let ζ := deck j (g.movingZ x)
  let a := g.movingSheetMomentum c j x
  let A := g.transferA c (energy ζ) d a
  let B := g.transferB c (energy ζ) d a
  let A' := g.sheetTransferA c j x (s+1)
  let B' := g.sheetTransferB c j x (s+1)
  change max 1 (2*D/δ+1)≤d at hd
  have hd1 := (le_max_left _ _).trans hd
  have hd0 := zero_lt_one.trans_le hd1
  have hA : ‖A'-A‖≤D/d^(2*s+4) := by
    rw [norm_sub_rev,show 2*s+4=2*(s+1)+2 by omega]
    exact (hx j hj).1
  have hB : ‖B'-B‖≤D/d^(2*s+4) := by
    rw [norm_sub_rev,show 2*s+4=2*(s+1)+2 by omega]
    exact (hx j hj).2
  have hp : d^2≤d^(2*s+4) := pow_le_pow_right₀ hd1 (by omega)
  have hsmall : D/d^(2*s+4)≤δ/(2*d) := by
    refine (div_le_div_of_nonneg_left hD (by positivity) hp).trans ?_
    have h := (le_max_right (1:ℝ) (2*D/δ+1)).trans hd
    have h' : 2*D≤δ*d := by
      have h'' := (div_le_iff₀ hδ).mp (show 2*D/δ≤d by linarith)
      linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right h' hd0.le]
  obtain ⟨hAn,hBn,hI,hAd,hOp⟩ := hs j hj A' B' (hA.trans hsmall) (hB.trans hsmall)
  have helper (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w)
      (hu' : u≤D/d^(2*s+4)) (hv' : v≤D/d^(2*s+4)) (hw' : w≤L) :
      2*u/(δ/d)+2*w*v/(δ/d)^2≤K/d^(2*s+2) := by
    calc
      _ ≤ 2*(D/d^(2*s+4))/(δ/d)+2*L*(D/d^(2*s+4))/(δ/d)^2 := by gcongr
      _ = (2*D/δ)/d^(2*s+3)+(2*L*D/δ^2)/d^(2*s+2) := by
        rw [show 2*s+4=(2*s+2)+2 by omega,pow_add,show 2*s+3=(2*s+2)+1 by omega,pow_succ]
        field_simp [hd0.ne',hδ.ne'] <;> ring
      _ ≤ _ := by
        rw [show K=2*D/δ+2*L*D/δ^2 from rfl,add_div]
        exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hd1 (by omega))) _
  have h1 := helper _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hB hA (hu j hj).2
  have h2 := helper _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA hB (hu j hj).1
  have hC : K≤K+2*M*K := le_add_of_nonneg_right (by positivity)
  refine ⟨hAn,hBn,hI.trans (h1.trans (div_le_div_of_nonneg_right hC (by positivity))),
    hAd.trans (h2.trans (div_le_div_of_nonneg_right hC (by positivity))),?_⟩
  exact hOp.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hM.le).trans
    (by rw [show M*(K/d^(2*s+2)+K/d^(2*s+2))=(2*M*K)/d^(2*s+2) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)))

end M15.Normalized.ComplexGeometry.LogGeometry
