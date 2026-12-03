import UniformLanczos.LegendreExteriorGrowth20261202
import UniformLanczos.ActualLegendreTails20261202
import UniformLanczos.ActualPotentialGap20261202

noncomputable section
open Set MeasureTheory Polynomial
open EulerianBridge.Saddle UniformLanczos.Lemma56
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
open UniformLanczos.ActualFreudAllOrders20261201
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualJacobiBandwidth20261202
open UniformLanczos.LegendreAffineEndpoint20261202
open UniformLanczos.LegendreExteriorGrowth20261202
open UniformLanczos.ActualLegendreEndpoint20261202
namespace UniformLanczos.ActualRestrictedRange20261202

theorem central_integral_bound (M : ℕ) (hM : 4≤M) (k : ℕ) :
    gM M (1/4)*(∫ x in (0:ℝ)..1/4,actualPoly M hM k x^2)≤1 := by
  let p := actualPoly M hM k
  have hp := actualPoly_continuous M hM k
  have hg := actual_gM_continuous (by omega : 3≤M)
  rw [← intervalIntegral.integral_const_mul]
  have hmono := closed_antitone (M:=M) (by omega : 3≤M)
    (s:=0) (b:=1/4) (by norm_num) (by norm_num)
  have h₁ : (∫ x in (0:ℝ)..1/4,gM M (1/4)*p x^2)≤
      ∫ x in (0:ℝ)..1/4,p x^2*gM M x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul (hp.pow 2)).intervalIntegrable (0:ℝ) (1/4))
      (((hp.pow 2).mul hg).intervalIntegrable (0:ℝ) (1/4))
    intro x hx
    rw [mul_comm (gM M (1/4))]
    exact mul_le_mul_of_nonneg_left (hmono hx ⟨by norm_num,le_rfl⟩ hx.2) (sq_nonneg _)
  have h₂ : (∫ x in (0:ℝ)..1/4,p x^2*gM M x)≤1 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [← actualPoly_normalization M hM k]
    exact setIntegral_le_integral (square_supported_integrable M hM p hp)
      (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (actual_gM_nonneg M x))
  exact h₁.trans h₂

theorem actual_exterior_polynomial (M : ℕ) (hM : 4≤M) (k : ℕ)
    {x : ℝ} (hx : |x|≤1/2) :
    gM M (1/4)*actualPoly M hM k x^2≤8*(4096:ℝ)^k := by
  let p := normalized M hM k
  let q := p.comp (affine 0 (1/4))
  have hp : p.natDegree≤k := normalized_degree_bound M hM k
  have hq : q.natDegree≤k := Polynomial.natDegree_comp_le.trans
    (by calc
      p.natDegree*(affine 0 (1/4)).natDegree≤k*1 :=
        Nat.mul_le_mul hp (affine_degree 0 (1/4))
      _=k := mul_one _)
  have hx' : |4*x|≤2 := by rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]; linarith
  have h := polynomial_exterior_l2 q k hq hx'
  have he : q.eval (4*x)=p.eval x := by
    dsimp [q]
    rw [Polynomial.eval_comp]
    congr 1
    simp [affine]
    <;> ring
  have hi := affine_square_integral p (s:=0) (x:=1/4) (by norm_num)
  change (∫ y in (0:ℝ)..1,(q.eval y)^2)=
    ((1/4:ℝ)-0)⁻¹*(∫ y in (0:ℝ)..1/4,(p.eval y)^2) at hi
  rw [he,hi] at h
  norm_num at h
  have hc := central_integral_bound M hM k
  change gM M (1/4)*(∫ y in (0:ℝ)..1/4,(p.eval y)^2)≤1 at hc
  have hh := mul_le_mul_of_nonneg_left h (actual_gM_nonneg M (1/4))
  change gM M (1/4)*(p.eval x)^2≤8*(4096:ℝ)^k
  calc
    _ ≤ 8*(4096:ℝ)^k*(gM M (1/4)*(∫ y in (0:ℝ)..1/4,(p.eval y)^2)) := by
      convert hh using 1 <;> ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hc (by positivity : 0≤8*(4096:ℝ)^k)

theorem direct_first_tail_bound (M k : ℕ) (hM : 4≤M)
    {s K : ℝ} (hs : 1/4<s) (hsb : s<1/2)
    (hgap : gM M s≤gM M (1/4)*Real.exp (-K*(M:ℝ))) :
    tailMass M (actualPoly M hM k) s≤8*(4096:ℝ)^k*Real.exp (-K*(M:ℝ)) := by
  let p := actualPoly M hM k
  let U := 8*(4096:ℝ)^k*Real.exp (-K*(M:ℝ))
  have h3 : 3≤M := by omega
  have hp := actualPoly_continuous M hM k
  have hg := actual_gM_continuous h3
  have heven (x : ℝ) : p (-x)^2*gM M (-x)=p x^2*gM M x := by
    rw [actual_square_even M hM k,actual_gM_even (by omega : 2≤M)]
  have hmono := closed_antitone (M:=M) h3 (s:=s) (b:=1/2) (by linarith) le_rfl
  have hb (x : ℝ) (hx : x∈Icc s (1/2)) : p x^2*gM M x≤U := by
    have hxabs : |x|≤1/2 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    have hq := actual_exterior_polynomial M hM k hxabs
    have hg' := (hmono ⟨le_rfl,hsb.le⟩ hx hx.1).trans hgap
    calc
      _ ≤ p x^2*(gM M (1/4)*Real.exp (-K*(M:ℝ))) :=
        mul_le_mul_of_nonneg_left hg' (sq_nonneg _)
      _ = (gM M (1/4)*p x^2)*Real.exp (-K*(M:ℝ)) := by ring
      _ ≤ U := mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
  have hconst : Continuous (fun _ : ℝ => U) := continuous_const
  have hright : (∫ x in s..(1/2:ℝ),p x^2*gM M x)≤(1/2-s)*U := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ => U) hsb.le
      (((hp.pow 2).mul hg).intervalIntegrable s (1/2))
      (hconst.intervalIntegrable s (1/2)) hb
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have hleft : (∫ x in -(1/2:ℝ)..-s,p x^2*gM M x)≤(1/2-s)*U := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ : ℝ => U)
      (show -(1/2:ℝ)≤-s by linarith)
      (((hp.pow 2).mul hg).intervalIntegrable (-(1/2:ℝ)) (-s))
      (hconst.intervalIntegrable (-(1/2:ℝ)) (-s))
      (fun x hx => by
        have hn : -x∈Icc s (1/2:ℝ) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
        rw [← heven x]
        exact hb (-x) hn)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have hlen : -s - -(1/2:ℝ) = 1/2-s := by ring
    rw [hlen] at h
    exact h
  have hsplit := support_tail_split (fun x => p x^2*gM M x)
    ((hp.pow 2).mul hg) (fun x hx => by
      change p x ^ 2 * gM M x = 0
      rw [actual_gM_zero_closed_outside h3 hx.le,mul_zero])
    (show 0<s by linarith) hsb.le
  change tailMass M p s=_ at hsplit
  rw [hsplit]
  have hu : 0≤U := by dsimp [U]; positivity
  have hcoeff : 2*(1/2-s)*U≤U := by nlinarith
  change _≤U
  linarith

end UniformLanczos.ActualRestrictedRange20261202
#print axioms UniformLanczos.ActualRestrictedRange20261202.central_integral_bound
#print axioms UniformLanczos.ActualRestrictedRange20261202.actual_exterior_polynomial
#print axioms UniformLanczos.ActualRestrictedRange20261202.direct_first_tail_bound
