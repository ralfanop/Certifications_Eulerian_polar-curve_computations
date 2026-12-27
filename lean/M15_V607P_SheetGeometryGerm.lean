import M15_V607O_AbsoluteSheetLeading
import M15_V607M_AbsoluteLogSource

/-! The full algebraic geometry of a shifted Eulerian ray.
The relative proper distance and derivative have different rational germs.
All errors here are flat to every inverse generator order on a bounded strip. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open StripFlat

theorem StripFlat.realAxis {f : ℝ×ℝ→ℂ} (hf : StripFlat 0 f)
    {B : ℝ} (hB : 0≤B) : StripFlat B (fun p => f (p.1,0)) := by
  intro N
  have ht : Tendsto (fun p : ℝ×ℝ => (p.1,(0:ℝ))) (tailFilter B) (tailFilter 0) :=
    (tailFilter_fst B).prodMk (tendsto_principal.mpr (Eventually.of_forall fun _ => by simp))
  have hh := ((hf N).comp ht).mul ((joint_shift_over_real hB).pow N)
  simp only [zero_mul,one_pow] at hh
  apply hh.congr'
  filter_upwards [tail_eventually B 1] with p hp
  have hx : (p.1:ℂ)≠0 := by exact_mod_cast (show p.1≠0 by linarith [hp.1])
  change (shifted 0 p.1)^N*f (p.1,0)*(shifted p.2 p.1/(p.1:ℂ))^N=_
  simp only [shifted,ofReal_zero,zero_mul,add_zero]
  rw [div_pow]
  field_simp [hx] <;> ring

theorem StripFlat.div_difference {B : ℝ} {f f' g g' : ℝ×ℝ→ℂ} {a' b b' : ℂ}
    (hf : StripFlat B (fun p => f p-f' p))
    (hg : StripFlat B (fun p => g p-g' p))
    (hf' : Tendsto f' (tailFilter B) (𝓝 a'))
    (hgT : Tendsto g (tailFilter B) (𝓝 b))
    (hg'T : Tendsto g' (tailFilter B) (𝓝 b'))
    (hb : b≠0) (hb' : b'≠0) :
    StripFlat B (fun p => f p/g p-f' p/g' p) := by
  simpa only [div_eq_mul_inv] using
    product_difference hf (hg.inverse_difference hgT hg'T hb hb') hf' (hgT.inv₀ hb)

theorem stripFlat_sinh_normalized {k : ℝ} (hk : 0<k) {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => Complex.sinh ((k:ℂ)*shifted p.2 p.1) /
      (Complex.sinh ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2)-1) := by
  have he := stripFlat_exp (show 0<2*k by positivity) hB
  have h0 := (stripFlat_exp (show 0<2*k by positivity) (B:=0) le_rfl).realAxis hB
  simp only [ofReal_mul,ofReal_ofNat,shifted,ofReal_zero,zero_mul,add_zero] at he h0 ⊢
  -- Keep the normalized hyperbolic identity exact, including its exponential phase.
  let E := fun p : ℝ×ℝ => Complex.exp (-(2*(k:ℂ))*(p.1+(p.2:ℂ)*I))
  let E0 := fun p : ℝ×ℝ => Complex.exp (-(2*(k:ℂ))*(p.1:ℂ))
  have he' : StripFlat B E := he
  have h0' : StripFlat B E0 := h0
  have hT := (tendsto_const_nhds (x:=(1:ℂ))).sub h0'.tendsto
  simp only [sub_zero] at hT
  apply ((h0'.sub he').mul_limit (hT.inv₀ one_ne_zero)).congr
  filter_upwards [hT.eventually_ne one_ne_zero] with p hp
  have hs (z : ℂ) : Complex.sinh ((k:ℂ)*z)=
      Complex.exp ((k:ℂ)*z)*(1-Complex.exp (-(2*(k:ℂ))*z))/2 := by
    unfold Complex.sinh
    have hprod : Complex.exp ((k:ℂ)*z)*Complex.exp (-(2*(k:ℂ))*z)=
      Complex.exp (-((k:ℂ)*z)) := by rw [← Complex.exp_add]; ring_nf
    rw [mul_sub,mul_one,hprod]
  have hx : Complex.exp ((k:ℂ)*(p.1+(p.2:ℂ)*I)) =
      Complex.exp ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2 := by
    rw [shiftExp,← Complex.exp_add]; congr 1; ring
  rw [hs,hs,hx]
  change (E0 p-E p)*(1-E0 p)⁻¹=
    (Complex.exp ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2*(1-E p)/2)/
      (Complex.exp ((k:ℂ)*(p.1:ℂ))*(1-E0 p)/2*shiftExp k p.2)-1
  field_simp [show 1-E0 p≠0 from hp,Complex.exp_ne_zero,shiftExp_ne] <;> ring

def distanceRatioGerm (n : ℕ) (y u : ℝ) : ℂ :=
  ((1+(y:ℂ)*I*(u:ℂ))^((n-1)*2))⁻¹

def jacobianRatioGerm (k : ℝ) (n : ℕ) (y u : ℝ) : ℂ :=
  distanceRatioGerm n y u *
    (ellGerm k n ((u:ℂ)/(1+(y:ℂ)*I*(u:ℂ)))/ellGerm k n (u:ℂ))

theorem stripFlat_F_ratio {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) {B : ℝ} (hB : 0≤B) :
    StripFlat B (fun p => F k n (shifted p.2 p.1)/(F k n p.1*shiftExp k p.2^n)-
      (shifted p.2 p.1/(p.1:ℂ))⁻¹^(n-1)) := by
  let z := fun p : ℝ×ℝ => shifted p.2 p.1/(p.1:ℂ)
  let s := fun p : ℝ×ℝ => Complex.sinh ((k:ℂ)*shifted p.2 p.1)/
    (Complex.sinh ((k:ℂ)*(p.1:ℂ))*shiftExp k p.2)
  have hz := joint_shift_over_real hB
  have hs := joint_sinh_normalized hk B
  have ht := (stripFlat_sinh_normalized hk hB).power_difference hs
    (tendsto_const_nhds (x:=(1:ℂ))) n
  simp only [one_pow] at ht
  apply (ht.mul_limit ((hz.inv₀ one_ne_zero).pow (n-1))).congr
  obtain ⟨R,hR,hreg⟩ := strip_sinh_lower hk B
  filter_upwards [tail_eventually B R] with p hp
  have hxpos := hR.trans_le hp.1
  have hx0 : (p.1:ℂ)≠0 := by exact_mod_cast hxpos.ne'
  have hz0 : shifted p.2 p.1≠0 := by
    intro h; have hh := congrArg Complex.re h
    rw [shifted_re,zero_re] at hh; linarith
  have hk0 : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have hs0 : Complex.sinh ((k:ℂ)*(p.1:ℂ))≠0 := by
    have hh := (hreg (p.1:ℂ) (by simpa using hp.1) (by simpa using hB)).1
    intro h; rw [h,norm_zero] at hh; norm_num at hh
  have hz' : z p≠0 := div_ne_zero hz0 hx0
  change (s p^n-1)*(z p)⁻¹^(n-1)=_
  have he : F k n (shifted p.2 p.1)/(F k n p.1*shiftExp k p.2^n) =
      z p*(s p/z p)^n := by
    unfold F z s
    rw [sinhc_formula (mul_ne_zero hk0 hz0),sinhc_formula (mul_ne_zero hk0 hx0),div_pow]
    field_simp [hx0,hz0,hk0,hs0,shiftExp_ne] <;> ring
  rw [he]
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    change (s p^(n+1)-1)*(z p)⁻¹^n=z p*(s p/z p)^(n+1)-(z p)⁻¹^n
    generalize z p = Z at hz' ⊢
    generalize s p = S at ⊢
    rw [div_pow,inv_pow,_root_.pow_succ Z]
    field_simp [hz'] <;> ring

end M15.Normalized.ComplexGeometry
