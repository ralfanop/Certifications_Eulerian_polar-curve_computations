import M15_V607R_HomogeneousResolvent
import M15_V607O_EnvelopeCertificate

/-! A denominator-certified starting depth, independent of the requested refinement
index. All subsequent dyadic refinements have unweighted absolute error bounds. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

theorem computedDenominator_le_one (a b : ℂ) : computedDenominator a b≤1 :=
  min_le_left _ _

theorem computedMagnitude_ge_one (a b : ℂ) : 1≤computedMagnitude a b := by
  unfold computedMagnitude
  linarith [norm_nonneg a,norm_nonneg b]

theorem dyadic_refinement_pair {a b A B x y : ℂ} {E ε u : ℝ}
    (hE : 0≤E) (hu : 0≤u) (hu1 : u≤1)
    (hc : quotientCertificate a b (4*E) ε)
    (ha : ‖A-a‖≤E) (hb : ‖B-b‖≤E)
    (hx : ‖A-x‖≤E*u) (hy : ‖B-y‖≤E*u) :
    x≠0 ∧ y≠0 ∧
      ‖B/A-y/x‖≤2*ε*u ∧ ‖A/B-x/y‖≤2*ε*u := by
  let d := computedDenominator a b
  let M := computedMagnitude a b
  obtain ⟨hd,hsmall,hcert⟩ := hc
  change 0<d at hd
  change 4*E≤d/2 at hsmall
  change 2*(4*E)*(d+M)≤ε*d^2 at hcert
  have hd1 : d≤1 := computedDenominator_le_one a b
  have hM : 1≤M := computedMagnitude_ge_one a b
  have hd2 : 0<d/2 := by positivity
  have hA : d/2≤‖A‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub a A 0
    rw [sub_zero,sub_zero,norm_sub_rev a A] at h
    linarith [computedDenominator_le_left a b]
  have hB : d/2≤‖B‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub b B 0
    rw [sub_zero,sub_zero,norm_sub_rev b B] at h
    linarith [computedDenominator_le_right a b]
  have hAM : ‖A‖≤2*M := by
    have h := norm_sub_le_norm_sub_add_norm_sub A a 0
    rw [sub_zero,sub_zero] at h
    linarith [computedMagnitude_ge_left a b]
  have hBM : ‖B‖≤2*M := by
    have h := norm_sub_le_norm_sub_add_norm_sub B b 0
    rw [sub_zero,sub_zero] at h
    linarith [computedMagnitude_ge_right a b]
  have hsmall' : E*u≤(d/2)/2 := by
    have h := mul_le_mul_of_nonneg_left hu1 hE
    linarith
  have hx' : ‖x-A‖≤E*u := by rwa [norm_sub_rev]
  have hy' : ‖y-B‖≤E*u := by rwa [norm_sub_rev]
  obtain ⟨hxn,hi⟩ := quotient_perturbation_bound hd2 hA (hx'.trans hsmall') hx' hy' hBM
  obtain ⟨hyn,hj⟩ := quotient_perturbation_bound hd2 hB (hy'.trans hsmall') hy' hx' hAM
  have hest : 2*(E*u)/(d/2)+2*(2*M)*(E*u)/(d/2)^2≤2*ε*u := by
    have h := mul_le_mul_of_nonneg_right hcert (show 0≤2*u by positivity)
    apply (le_of_mul_le_mul_right ?_ (show 0<d^2 by positivity))
    rw [show (2*(E*u)/(d/2)+2*(2*M)*(E*u)/(d/2)^2)*d^2 =
      4*E*u*d+16*M*E*u by field_simp [hd.ne']; ring]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hE hu) hd.le) (show 0≤(12:ℝ) by norm_num)]
  exact ⟨hxn,hyn,(by rw [norm_sub_rev]; exact hi.trans hest),
    (by rw [norm_sub_rev]; exact hj.trans hest)⟩

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem resummedPairError_nonneg (ζ : ℂ) (N : ℕ) : 0≤g.resummedPairError c ζ N :=
  (entireCauchyError_pos _ _ _).le.trans (le_max_left _ _)

theorem resummedPairError_add (ζ : ℂ) (N m : ℕ) :
    g.resummedPairError c ζ (N+m)=g.resummedPairError c ζ N*(1/2:ℝ)^m := by
  unfold resummedPairError entireCauchyError
  simp only [pow_add,← mul_assoc]
  exact (max_mul_of_nonneg _ _ (by positivity)).symm

def dyadicSeedCertificate (R : ℝ) (ζ : ℂ) (N : ℕ) : Prop :=
  quotientCertificate (g.resummedA c ζ N) (g.resummedB c ζ N)
    (4*g.resummedPairError c ζ N) (1/(4*(1+4*g.coreCauchyEnvelope c R)))

theorem dyadicSeedCertificate_eventually (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0) :
    ∀ᶠ N : ℕ in atTop, g.dyadicSeedCertificate c R ζ N := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hw
  have hM := g.coreCauchyEnvelope_pos c R
  have hE : Tendsto (fun N => 4*g.resummedPairError c ζ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (g.resummedPairError_tendsto c ζ).const_mul 4
  exact quotientCertificate_eventually
    (entirePartialSum_tendsto (g.centerA_entire_diff c) ζ)
    (entirePartialSum_tendsto (g.centerB_entire_diff c) ζ)
    hE ha hb (by positivity)

def dyadicSeedOrder (R : ℝ) (ζ : ℂ) : ℕ := by
  classical
  exact if h : ∃ N, g.dyadicSeedCertificate c R ζ N then Nat.find h else 0

theorem dyadicSeedOrder_certified (R : ℝ) (ζ : ℂ) (hw : g.W c ζ≠0) :
    g.dyadicSeedCertificate c R ζ (g.dyadicSeedOrder c R ζ) := by
  classical
  have h := (g.dyadicSeedCertificate_eventually c R ζ hw).exists
  unfold dyadicSeedOrder
  rw [dif_pos h]
  exact Nat.find_spec h

theorem dyadicSeed_refine (R : ℝ) (ζ : ℂ) (N m : ℕ)
    (h : g.dyadicSeedCertificate c R ζ N) :
    let a := g.resummedA c ζ (N+m)
    let b := g.resummedB c ζ (N+m)
    a≠0 ∧ b≠0 ∧
      ‖g.impedance c ζ-b/a‖≤(1/2:ℝ)^m/(2*(1+4*g.coreCauchyEnvelope c R)) ∧
      ‖g.admittance c ζ-a/b‖≤(1/2:ℝ)^m/(2*(1+4*g.coreCauchyEnvelope c R)) := by
  have hM := g.coreCauchyEnvelope_pos c R
  obtain ⟨ha,hb⟩ := g.resummedPair_error c ζ N
  obtain ⟨hx,hy⟩ := g.resummedPair_error c ζ (N+m)
  rw [g.resummedPairError_add] at hx hy
  obtain ⟨hn,hm,hi,hj⟩ := dyadic_refinement_pair (g.resummedPairError_nonneg c ζ N)
    (by positivity : 0≤(1/2:ℝ)^m) (pow_le_one₀ (by norm_num) (by norm_num))
    h ha hb hx hy
  have he : 2*(1/(4*(1+4*g.coreCauchyEnvelope c R)))*(1/2:ℝ)^m=
      (1/2:ℝ)^m/(2*(1+4*g.coreCauchyEnvelope c R)) := by
    field_simp
    <;> ring
  rw [he] at hi hj
  exact ⟨hn,hm,hi,hj⟩

end M15.Normalized.ComplexGeometry.LogGeometry
