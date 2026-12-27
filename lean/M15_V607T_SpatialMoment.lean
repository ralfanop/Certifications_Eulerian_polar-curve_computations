import M15_V607T_ForwardPotential

/-! Identification of the inward Laplace moments with exact physical
spatial primitives, not merely asymptotic surrogate integrals. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
open scoped Interval
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def spatialMoment (m : ℕ) (d : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..d,(t:ℂ)^(m+2)*g.spatialPotential c t

theorem spatialMoment_deriv (m : ℕ) (d : ℝ) :
    HasDerivAt (g.spatialMoment c m) ((d:ℂ)^(m+2)*g.spatialPotential c d) d := by
  have h : Continuous (fun t : ℝ => (t:ℂ)^(m+2)*g.spatialPotential c t) := (Complex.continuous_ofReal.pow (m+2)).mul (g.spatialPotential_continuous c)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem spatialMoment_zero (m : ℕ) : g.spatialMoment c m 0=0 := by simp [spatialMoment]

theorem spatialMoment_eq_forward (m : ℕ) (hm : 2≤m) (ell : ℝ) :
    g.spatialMoment c m (Real.exp ell)=(Real.exp ell:ℂ)^(m-1)*
      g.forwardPotentialMoment c (m-1:ℝ) ell := by
  let a := (m:ℝ)-1
  let b := (Real.exp ell:ℂ)^(m-1)
  let f := fun s : ℝ => (Real.exp (a*(1-s)):ℂ)*g.forwardPotential c ell s
  let H := fun s : ℝ => g.spatialMoment c m (Real.exp (ell+1-s))
  have ha : 1≤a := by dsimp [a]; exact_mod_cast (show 1≤(m:ℤ)-1 by omega)
  obtain ⟨C,hC,hb⟩ := g.centralLogPotential_bound c
  have hi : IntegrableOn f (Ioi (1:ℝ)) :=
    (backwardLaplace_integrable_bound ha hC (g.forwardPotential_cont c ell).stronglyMeasurable
      (fun s _ => hb (ell+1-s) 1) (show (1:ℝ)≤1 from le_rfl)).1
  have hder (s : ℝ) : HasDerivAt H (-b*f s) s := by
    have hd : HasDerivAt (fun s : ℝ => Real.exp (ell+1-s)) (-Real.exp (ell+1-s)) s := by
      simpa using ((hasDerivAt_const s (ell+1)).sub (hasDerivAt_id s)).exp
    have hh := (g.spatialMoment_deriv c m _).scomp s hd
    convert hh using 1
    let t := Real.exp (ell+1-s)
    have hpow : (t:ℂ)^(m-1)=b*(Real.exp (a*(1-s)):ℂ) := by
      dsimp [t,b,a]
      rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      congr 2
      rw [Nat.cast_sub (by omega : 1≤m)]
      push_cast
      ring
    change -b*((Real.exp (a*(1-s)):ℂ)*g.forwardPotential c ell s)=
      (-t) • ((t:ℂ)^(m+2)*g.spatialPotential c t)
    rw [Complex.real_smul,Complex.ofReal_neg]
    have hp : g.forwardPotential c ell s=(t:ℂ)^4*g.spatialPotential c t := by
      unfold forwardPotential centralLogPotential
      rw [add_sub_cancel_right]
    rw [hp]
    calc
      _ = -(b*(Real.exp (a*(1-s)):ℂ))*((t:ℂ)^4*g.spatialPotential c t) := by ring
      _ = _ := by rw [← hpow,show m+2=m-1+3 by omega,pow_add]; ring
  have hlim : Tendsto H atTop (𝓝 0) := by
    have hq : Tendsto (fun s : ℝ => ell+1-s) atTop atBot := by
      have Hn : Tendsto (fun s : ℝ => -s) atTop atBot := tendsto_neg_atTop_atBot
      exact (tendsto_atBot_add_const_left atTop (ell+1) Hn).congr (fun s => by ring)
    have ht : Tendsto (fun s : ℝ => Real.exp (ell+1-s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hq
    have hc : Tendsto (g.spatialMoment c m) (𝓝 0) (𝓝 (g.spatialMoment c m 0)) := (g.spatialMoment_deriv c m 0).continuousAt.tendsto
    have Hc := hc.comp ht
    rw [g.spatialMoment_zero c m] at Hc
    exact Hc
  have hi' : IntegrableOn (fun s => -b*f s) (Ioi (1:ℝ)) := hi.const_mul _
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=1) (fun s _ => hder s) hi' hlim
  rw [integral_const_mul,zero_sub] at hh
  have he : H 1=g.spatialMoment c m (Real.exp ell) := by simp [H]
  have hF : (∫ s in Ioi (1:ℝ),f s)=g.forwardPotentialMoment c a ell :=
    (backwardLaplace_eq a _ 1).symm
  rw [he,hF] at hh
  simpa only [neg_mul,neg_inj] using hh.symm

theorem spatialMoment_absolute_layers (m : ℕ) (hm : 2≤m) :
    ∃! Q : ℕ→ℂ[X], (∀ j,(Q j).natDegree≤j) ∧
      HasLogLayers (fun ell => g.spatialMoment c m (Real.exp ell)/(Real.exp ell:ℂ)^(m-1)) Q := by
  obtain ⟨Q,hQ,h⟩ := g.forwardPotentialMoment_layers c (a:=(m:ℝ)-1) (by exact_mod_cast (show 1≤(m:ℤ)-1 by omega))
  have he : (fun ell => g.spatialMoment c m (Real.exp ell)/(Real.exp ell:ℂ)^(m-1))=
      g.forwardPotentialMoment c ((m:ℝ)-1) := by
    funext ell
    rw [g.spatialMoment_eq_forward c m hm ell]
    have hn : (Real.exp ell:ℂ)≠0 := by exact_mod_cast (Real.exp_pos ell).ne'
    field_simp [hn]
  rw [he]
  exact ⟨Q,⟨hQ,h⟩,fun P hP => logLayers_unique hP.2 h⟩

end M15.Normalized.ComplexGeometry.LogGeometry
