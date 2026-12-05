import Mathlib

noncomputable section
open Filter Set
open scoped Topology

namespace Manuscript15.EBDilogarithm

def coeff (n : ℕ) : ℝ := 1/((n:ℝ)+2)^2
def tail (z : ℝ) : ℝ := ∑' n : ℕ, coeff n*z^n
def dilog (z : ℝ) : ℝ := ∑' n : ℕ, z^(n+1)/((n:ℝ)+1)^2
def invariant (a m : ℝ) (l : ℕ) : ℝ := a^2+m^2/((l:ℝ)+1)^2
def resolvent (a m z : ℝ) : ℝ := ∑' n : ℕ, invariant a m (n+1)*z^n

theorem coeff_summable : Summable coeff := by
  have hs := (summable_nat_add_iff 2).2 hasSum_zeta_two.summable
  change Summable (fun n : ℕ => 1/((n:ℝ)+2)^2)
  simpa [Nat.cast_add] using hs

theorem coeff_sum : (∑' n, coeff n) = Real.pi^2/6-1 := by
  let f : ℕ → ℝ := fun n => 1/(n:ℝ)^2
  have h := hasSum_zeta_two.tsum_eq
  change (∑' n, f n)=Real.pi^2/6 at h
  have hf : Summable f := hasSum_zeta_two.summable
  have hg := (summable_nat_add_iff 1).2 hf
  rw [hf.tsum_eq_zero_add, hg.tsum_eq_zero_add] at h
  have he : (fun n : ℕ => f (n+1+1)) = coeff := by
    funext n
    simp [f,coeff,Nat.cast_add]
    ring_nf
  rw [he] at h
  norm_num [f] at h
  linarith

theorem tail_summable (z : ℝ) (hz : |z| < 1) : Summable (fun n => coeff n*z^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_abs_lt_one (r:=|z|) (by simpa using hz))
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (show 0≤coeff n by unfold coeff; positivity)]
  have hc : coeff n≤1 := by
    unfold coeff
    apply (div_le_one (by positivity)).2
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  simpa using mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg z) n)

theorem dilog_summable (z : ℝ) (hz : |z| < 1) :
    Summable (fun n : ℕ => z^(n+1)/((n:ℝ)+1)^2) := by
  apply (summable_nat_add_iff 1).1
  have hs := (tail_summable z hz).mul_left (z^2)
  convert hs using 1
  funext n
  unfold coeff
  push_cast
  rw [show n+1+1=n+2 by omega,pow_add]
  ring

theorem dilog_split (z : ℝ) (hz : |z| < 1) : dilog z=z+z^2*tail z := by
  unfold dilog tail
  rw [(dilog_summable z hz).tsum_eq_zero_add,← tsum_mul_left]
  norm_num
  congr 1
  funext n
  unfold coeff
  push_cast
  rw [show n+1+1=n+2 by omega,pow_add]
  ring

theorem dilog_quotient (z : ℝ) (hz : |z| < 1) (hz0 : z≠0) :
    (dilog z-z)/z^2=tail z := by
  rw [dilog_split z hz]
  field_simp [hz0]
  <;> ring

theorem resolvent_split (a m z : ℝ) (hz : |z| < 1) :
    resolvent a m z=a^2/(1-z)+m^2*tail z := by
  have hg := (summable_geometric_of_abs_lt_one hz).mul_left (a^2)
  have ht := (tail_summable z hz).mul_left (m^2)
  have he : (fun n : ℕ => invariant a m (n+1)*z^n)=
      fun n => a^2*z^n+m^2*(coeff n*z^n) := by
    funext n
    unfold invariant coeff
    push_cast
    ring_nf
  unfold resolvent tail
  rw [he,hg.tsum_add ht,tsum_mul_left,tsum_mul_left,tsum_geometric_of_abs_lt_one hz]
  ring

theorem resolvent_dilog (a m z : ℝ) (hz : |z| < 1) (hz0 : z≠0) :
    resolvent a m z=a^2/(1-z)+m^2*((dilog z-z)/z^2) := by
  rw [dilog_quotient z hz hz0,resolvent_split a m z hz]

theorem tail_at_zero : tail 0=1/4 := by
  unfold tail
  rw [tsum_eq_single 0]
  · norm_num [coeff]
  · intro n hn
    simp [zero_pow hn]

/-- The left Abel limit, using the imported Abel theorem and Basel sum. -/
theorem tail_limit : Tendsto tail (𝓝[<] (1:ℝ)) (𝓝 (Real.pi^2/6-1)) := by
  have h := coeff_summable.hasSum.tendsto_sum_nat
  rw [coeff_sum] at h
  exact Real.tendsto_tsum_powerSeries_nhdsWithin_lt h

theorem residual_limit (a m : ℝ) :
    Tendsto (fun z => resolvent a m z-a^2/(1-z))
      (𝓝[<] (1:ℝ)) (𝓝 (m^2*(Real.pi^2/6-1))) := by
  apply ((tendsto_const_nhds (x:=m^2)).mul tail_limit).congr'
  have hL : ∀ᶠ z : ℝ in 𝓝[<] (1:ℝ), z<1 := self_mem_nhdsWithin
  have hR : ∀ᶠ z : ℝ in 𝓝[<] (1:ℝ), -1<z :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hL,hR] with z h1 h2
  rw [resolvent_split a m z (abs_lt.mpr ⟨h2,h1⟩)]
  ring

theorem atom_limit (a m : ℝ) :
    Tendsto (fun z => (1-z)*resolvent a m z)
      (𝓝[<] (1:ℝ)) (𝓝 (a^2)) := by
  have ht : Tendsto (fun z : ℝ => 1-z) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun z : ℝ => 1-z) (𝓝[<] (1:ℝ)) (𝓝 (1-1)))
  have h := (tendsto_const_nhds (x:=a^2)).add (ht.mul ((tendsto_const_nhds (x:=m^2)).mul tail_limit))
  simp only [zero_mul,add_zero] at h
  apply h.congr'
  have hL : ∀ᶠ z : ℝ in 𝓝[<] (1:ℝ), z<1 := self_mem_nhdsWithin
  have hR : ∀ᶠ z : ℝ in 𝓝[<] (1:ℝ), -1<z :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hL,hR] with z h1 h2
  rw [resolvent_split a m z (abs_lt.mpr ⟨h2,h1⟩)]
  have hn : 1-z≠0 := by linarith
  field_simp [hn]
  <;> ring

theorem mass_recovery_limit (a m : ℝ) :
    Tendsto (fun z => 6/(Real.pi^2-6)*(resolvent a m z-a^2/(1-z)))
      (𝓝[<] (1:ℝ)) (𝓝 (m^2)) := by
  have hp : Real.pi^2-6≠0 := by nlinarith [Real.pi_gt_three]
  have h := (tendsto_const_nhds (x:=6/(Real.pi^2-6))).mul (residual_limit a m)
  convert h using 1
  field_simp [hp]
  <;> ring

end Manuscript15.EBDilogarithm

#print axioms Manuscript15.EBDilogarithm.coeff_summable
#print axioms Manuscript15.EBDilogarithm.coeff_sum
#print axioms Manuscript15.EBDilogarithm.tail_summable
#print axioms Manuscript15.EBDilogarithm.dilog_summable
#print axioms Manuscript15.EBDilogarithm.dilog_split
#print axioms Manuscript15.EBDilogarithm.dilog_quotient
#print axioms Manuscript15.EBDilogarithm.resolvent_split
#print axioms Manuscript15.EBDilogarithm.resolvent_dilog
#print axioms Manuscript15.EBDilogarithm.tail_at_zero
#print axioms Manuscript15.EBDilogarithm.tail_limit
#print axioms Manuscript15.EBDilogarithm.residual_limit
#print axioms Manuscript15.EBDilogarithm.atom_limit
#print axioms Manuscript15.EBDilogarithm.mass_recovery_limit
