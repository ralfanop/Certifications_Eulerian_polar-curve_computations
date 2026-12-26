import M15_V590I_ModeUniqueness
import M15_V574E_Wronskian
import M15_V574H_ContourPoles

/-! Precise resonance criterion and non-cancellation of the Green kernel
pole. The analytic-continuation data are explicit hypotheses, not axioms
or an assertion that those data have already been constructed. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
namespace M15.SpatialContinuation
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave

def concreteProfile (n : ℕ) : Profile := (M15.Normalized.normalizedGenerator n).scatteringProfile

def coeff (n : ℕ) (c q : ℂ) (x : ℝ) : ℂ :=
  Parametric.physicalPotential (concreteProfile n) 1 c x-q^2

theorem coeff_cont (n : ℕ) (c q : ℂ) : Continuous (coeff n c q) :=
  (Parametric.physicalPotential_cont (concreteProfile n) 1 c).sub continuous_const

theorem coeff_even (n : ℕ) (c q : ℂ) (x : ℝ) :
    coeff n c q (-x) = coeff n c q x := by
  unfold coeff
  rw [Parametric.physicalPotential_even]

theorem concrete_right_solves (n : ℕ) (c : ℂ) (q : UpperWave) :
    solvesReal (coeff n c q.q) (rightJost q (concreteProfile n) 1 c) :=
  ⟨fun x => (rightJost_deriv q (concreteProfile n) 1 c x).differentiableAt,
   rightJost_ode q (concreteProfile n) 1 c⟩

theorem concrete_left_solves (n : ℕ) (c : ℂ) (q : UpperWave) :
    solvesReal (coeff n c q.q) (ComplexWave.leftJost q (concreteProfile n) 1 c) :=
  ⟨fun x => (ComplexWave.leftJost_deriv q (concreteProfile n) 1 c x).differentiableAt,
   ComplexWave.leftJost_ode q (concreteProfile n) 1 c⟩

theorem concrete_right_nonzero (n : ℕ) (c : ℂ) (q : UpperWave) :
    rightJost q (concreteProfile n) 1 c ≠ 0 := by
  intro h
  have ht := rightJost_normalized q (concreteProfile n) 1 c
  rw [h] at ht
  simp only [Pi.zero_apply,mul_zero] at ht
  have he : (0:ℂ)=1 := tendsto_nhds_unique tendsto_const_nhds ht
  exact zero_ne_one he

theorem concrete_left_nonzero (n : ℕ) (c : ℂ) (q : UpperWave) :
    ComplexWave.leftJost q (concreteProfile n) 1 c ≠ 0 := by
  intro h
  have ht := leftJost_normalized q (concreteProfile n) 1 c
  rw [h] at ht
  simp only [Pi.zero_apply,mul_zero] at ht
  have he : (0:ℂ)=1 := tendsto_nhds_unique tendsto_const_nhds ht
  exact zero_ne_one he

theorem concrete_upper_mode_iff (n : ℕ) (c : ℂ) (q : UpperWave) :
    ComplexWave.determinant q (concreteProfile n) 1 c = 0 ↔
    commonOutgoingMode (ComplexWave.leftJost q (concreteProfile n) 1 c)
      (rightJost q (concreteProfile n) 1 c) := by
  rw [← wronskian_zero_iff_common_mode (coeff_cont n c q.q)
    (concrete_left_solves n c q) (concrete_right_solves n c q)
    (concrete_left_nonzero n c q) (concrete_right_nonzero n c q) (0:ℝ)]
  change _ ↔ ComplexWave.wronskian q (concreteProfile n) 1 c 0=0
  exact (determinant_zero_iff_wronskian q (concreteProfile n) 1 c 0)

theorem concrete_upper_parity_iff (n : ℕ) (c : ℂ) (q : UpperWave) :
    ComplexWave.determinant q (concreteProfile n) 1 c = 0 ↔
    rightJost q (concreteProfile n) 1 c 0 = 0 ∨
    deriv (rightJost q (concreteProfile n) 1 c) 0=0 :=
  determinant_zero_iff_throat q (concreteProfile n) 1 c

def spectralW (f g : ℂ → ℝ → ℂ) (x : ℝ) (q : ℂ) :=
  realWronskian (f q) (g q) x

theorem spectralW_analytic {s : Set ℂ} {f g : ℂ → ℝ → ℂ} (x : ℝ)
    (hf : AnalyticOnNhd ℂ (fun q => f q x) s)
    (hg : AnalyticOnNhd ℂ (fun q => g q x) s)
    (hfd : AnalyticOnNhd ℂ (fun q => deriv (f q) x) s)
    (hgd : AnalyticOnNhd ℂ (fun q => deriv (g q) x) s) :
    AnalyticOnNhd ℂ (spectralW f g x) s :=
  (hf.mul hgd).sub (hfd.mul hg)

theorem spectralW_identification {s : Set ℂ} (hs : IsPreconnected s)
    {q₀ : ℂ} (h₀ : q₀ ∈ s) {f g : ℂ → ℝ → ℂ} {D : ℂ → ℂ} (x : ℝ)
    (hW : AnalyticOnNhd ℂ (spectralW f g x) s)
    (hD : AnalyticOnNhd ℂ D s)
    (hmatch : ∀ᶠ q in 𝓝 q₀, spectralW f g x q=2*I*q*D q) :
    EqOn (spectralW f g x) (fun q => 2*I*q*D q) s :=
  hW.eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul hD) hs h₀ hmatch

theorem continued_mode_iff {n : ℕ} {c q : ℂ} (hq : q ≠ 0)
    {f g : ℂ → ℝ → ℂ} {D : ℂ → ℂ}
    (hf : solvesReal (coeff n c q) (f q)) (hg : solvesReal (coeff n c q) (g q))
    (hfn : f q≠0) (hgn : g q≠0) (x : ℝ)
    (hW : spectralW f g x q=2*I*q*D q) :
    D q=0 ↔ commonOutgoingMode (f q) (g q) := by
  rw [← wronskian_zero_iff_common_mode (coeff_cont n c q) hf hg hfn hgn x]
  change _ ↔ spectralW f g x q=0
  rw [hW,mul_eq_zero]
  simp [Complex.I_ne_zero,hq]

def localPole (f : ℂ → ℂ) (q : ℂ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h q ∧ h q ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] q, f w = (w-q)⁻¹^m*h w

theorem pole_nonzero_factor {f D : ℂ → ℂ} {q : ℂ} {m : ℕ}
    (hD : localPole (fun w => (D w)⁻¹) q m)
    (hf : AnalyticAt ℂ f q) (hf0 : f q ≠ 0) :
    localPole (fun w => f w/D w) q m := by
  obtain ⟨hm,h,hha,hh0,hhe⟩ := hD
  refine ⟨hm,fun w => f w*h w,hf.mul hha,mul_ne_zero hf0 hh0,?_⟩
  filter_upwards [hhe] with w hw
  rw [div_eq_mul_inv,hw]
  ring

theorem analytic_inverse_pole {D : ℂ → ℂ} {q : ℂ} (hD : AnalyticAt ℂ D q)
    (hnot : ¬ ∀ᶠ w in 𝓝 q, D w=0) (hz : D q=0) :
    ∃ m : ℕ, localPole (fun w => (D w)⁻¹) q m := by
  obtain ⟨m,g,hg,hg0,he⟩ :=
    hD.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  have hm : 0 < m := by
    by_contra! hh
    have hm0 : m=0 := Nat.eq_zero_of_le_zero hh
    have hv : D q = g q := by simpa [hm0] using (Filter.EventuallyEq.eq_of_nhds he)
    exact hg0 (hv ▸ hz)
  refine ⟨m,hm,fun w => (g w)⁻¹,hg.inv hg0,inv_ne_zero hg0,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw
  rw [hw, smul_eq_mul,mul_inv,← inv_pow]

theorem common_mode_nonzero_product {f g : ℝ → ℂ} (_hf : f≠0) (_hg : g≠0)
    (h : commonOutgoingMode f g) : ∃ x : ℝ, f x*g x ≠ 0 := by
  obtain ⟨u,hu,⟨c,hc⟩,⟨d,hd⟩⟩ := h
  have hx : ∃ x, u x≠0 := by
    by_contra! hn
    exact hu (funext hn)
  obtain ⟨x,hx⟩ := hx
  refine ⟨x,mul_ne_zero ?_ ?_⟩
  · intro h0
    apply hx
    rw [hc]; change c*f x=0; rw [h0,mul_zero]
  · intro h0
    apply hx
    rw [hd]; change d*g x=0; rw [h0,mul_zero]

def diagonalGreen (f g : ℂ → ℝ → ℂ) (D : ℂ → ℂ) (x : ℝ) (q : ℂ) :=
  -f q x*g q x/(2*I*q*D q)

theorem actual_mode_gives_green_pole {n : ℕ} {c q : ℂ} (hq : q≠0)
    {f g : ℂ → ℝ → ℂ} {D : ℂ → ℂ}
    (hf : solvesReal (coeff n c q) (f q)) (hg : solvesReal (coeff n c q) (g q))
    (hfn : f q≠0) (hgn : g q≠0)
    (hmatch : spectralW f g 0 q=2*I*q*D q)
    (hD : AnalyticAt ℂ D q)
    (hnot : ¬ ∀ᶠ w in 𝓝 q, D w=0)
    (hfa : ∀ x : ℝ, AnalyticAt ℂ (fun w => f w x) q)
    (hga : ∀ x : ℝ, AnalyticAt ℂ (fun w => g w x) q)
    (hz : D q=0) :
    ∃ m x, localPole (diagonalGreen f g D x) q m ∧
      localPole (fun w => (D w)⁻¹) q m := by
  have hout := (continued_mode_iff hq hf hg hfn hgn 0 hmatch).mp hz
  obtain ⟨x,hx⟩ := common_mode_nonzero_product hfn hgn hout
  obtain ⟨m,hm⟩ := analytic_inverse_pole hD hnot hz
  let numerator := fun w : ℂ => -f w x*g w x/(2*I*w)
  have hn : AnalyticAt ℂ numerator q :=
    ((hfa x).neg.mul (hga x)).div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hq)
  have hn0 : numerator q≠0 := by
    unfold numerator
    apply div_ne_zero
    · simpa only [neg_mul,neg_ne_zero] using hx
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hq
  have hh := pole_nonzero_factor hm hn hn0
  have he : diagonalGreen f g D x = fun w => numerator w/D w := by
    funext w
    unfold diagonalGreen numerator
    rw [div_div]
  exact ⟨m,x,he.symm ▸ hh,hm⟩

theorem localPole_not_analytic {f : ℂ → ℂ} {q : ℂ} {m : ℕ}
    (hp : localPole f q m) : ¬ AnalyticAt ℂ f q := by
  intro hf
  obtain ⟨hm,g,hg,hg0,he⟩ := hp
  have hw : ∀ᶠ w in 𝓝[≠] q, (w-q)^m*f w=g w := by
    filter_upwards [he,self_mem_nhdsWithin] with w hww hwq
    have hne : w-q ≠ 0 := sub_ne_zero.mpr hwq
    rw [hww,← mul_assoc,← mul_pow,mul_inv_cancel₀ hne,one_pow,one_mul]
  have ht : Tendsto (fun w : ℂ => (w-q)^m*f w) (𝓝[≠] q) (𝓝 ((q-q)^m*f q)) :=
    ((((continuousAt_id.sub continuousAt_const).pow m).mul hf.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hzero : (q-q)^m*f q=0 := by simp [zero_pow (Nat.ne_of_gt hm)]
  rw [hzero] at ht
  have hgt : Tendsto g (𝓝[≠] q) (𝓝 (g q)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hg0 (tendsto_nhds_unique hgt (ht.congr' hw))

theorem diagonalGreen_pole_implies_D_zero {f g : ℂ → ℝ → ℂ} {D : ℂ → ℂ}
    {q : ℂ} {x : ℝ} {m : ℕ} (hq : q ≠ 0)
    (hf : AnalyticAt ℂ (fun w => f w x) q)
    (hg : AnalyticAt ℂ (fun w => g w x) q) (hD : AnalyticAt ℂ D q)
    (hp : localPole (diagonalGreen f g D x) q m) : D q=0 := by
  by_contra hd
  apply localPole_not_analytic hp
  exact (hf.neg.mul hg).div ((analyticAt_const.mul analyticAt_id).mul hD)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hq) hd)

theorem continued_green_pole_iff {n : ℕ} {c q : ℂ} (hq : q≠0)
    {f g : ℂ → ℝ → ℂ} {D : ℂ → ℂ}
    (hf : solvesReal (coeff n c q) (f q)) (hg : solvesReal (coeff n c q) (g q))
    (hfn : f q≠0) (hgn : g q≠0)
    (hmatch : spectralW f g 0 q=2*I*q*D q)
    (hD : AnalyticAt ℂ D q)
    (hnot : ¬ ∀ᶠ w in 𝓝 q, D w=0)
    (hfa : ∀ x : ℝ, AnalyticAt ℂ (fun w => f w x) q)
    (hga : ∀ x : ℝ, AnalyticAt ℂ (fun w => g w x) q) :
    (∃ m x, localPole (diagonalGreen f g D x) q m) ↔ commonOutgoingMode (f q) (g q) := by
  rw [← continued_mode_iff hq hf hg hfn hgn 0 hmatch]
  constructor
  · rintro ⟨m,x,hm⟩
    exact diagonalGreen_pole_implies_D_zero hq (hfa x) (hga x) hD hm
  · intro hz
    obtain ⟨m,x,hm,_⟩ := actual_mode_gives_green_pole hq hf hg hfn hgn hmatch hD hnot hfa hga hz
    exact ⟨m,x,hm⟩

end M15.SpatialContinuation
