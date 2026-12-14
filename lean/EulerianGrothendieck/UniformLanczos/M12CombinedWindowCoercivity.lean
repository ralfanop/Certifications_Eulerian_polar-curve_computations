import UniformLanczos.Rate516Stability

set_option maxHeartbeats 6000000
noncomputable section
open Finset UniformLanczos.Rate514 UniformLanczos.Rate514Assembly
open UniformLanczos.Rate516Weighted UniformLanczos.Rate516Stability
namespace UniformLanczos.M12CombinedWindowCoercivity

/-- Coercivity of the complete, already averaged residual operator.
Neither the separate off-diagonal kernel nor its instantaneous precursors
are required to have positive quadratic form. -/
def FullWindowCoercivity (W : Finset ℤ) (B : ℤ → ℤ → ℝ)
    (μ : ℤ → ℝ) (κ : ℝ) : Prop :=
  ∀ x : ℤ → ℝ, κ*(∑ k∈W,x k^2) ≤
    (∑ k∈W,∑ m∈W,B k m*x k*x m)+(∑ k∈W,μ k*x k^2)

theorem weighted_full_coercivity (W : Finset ℤ) (w : ℤ → ℝ) {ε : ℝ}
    (P B : ℤ → ℤ → ℝ) (d r μ : ℤ → ℝ) {κ S : ℝ}
    (hsym : ∀ k∈W, ∀ m∈W,B k m=B m k)
    (hfull : FullWindowCoercivity W B μ κ)
    (hss : ∀ k m, (w k-w m)^2*|B k m|≤ε^2*P k m*(w k*w m))
    (hP : ∀ k m,0≤P k m)
    (hPsym : ∀ k∈W,∀ m∈W,P k m=P m k)
    (hrow : ∀ k∈W, ∑ m∈W,P k m≤S)
    (hh : ∀ k∈W,r k=(∑ m∈W,B k m*d m)+μ k*d k)
    (hsmall : ε^2*S≤κ) :
    κ/2*(∑ k∈W,w k^2*d k^2)≤∑ k∈W,w k^2*d k*r k := by
  have hsplit := quad_split W B w d hsym
  have hcorr := correction_lower_general W B w d ε S P hsym hss hP hPsym hrow
  have h := hfull (fun k => w k*d k)
  simp only [mul_pow] at h
  have hexp : ∑ k∈W,w k^2*d k*r k =
      (∑ k∈W,w k^2*d k*∑ m∈W,B k m*d m)+(∑ k∈W,μ k*(w k^2*d k^2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hh k hk]
    ring
  have hX : 0≤∑ k∈W,w k^2*d k^2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hexp,hsplit]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) hX]

theorem centre_full_coercivity (W : Finset ℤ) (j : ℤ) (hj : j∈W)
    (w d r μ : ℤ → ℝ) (hwj : w j=1) (B P : ℤ → ℤ → ℝ)
    {ε S κ : ℝ} (hκ : 0<κ)
    (hsym : ∀ k∈W,∀ m∈W,B k m=B m k)
    (hfull : FullWindowCoercivity W B μ κ)
    (hss : ∀ k m,(w k-w m)^2*|B k m|≤ε^2*P k m*(w k*w m))
    (hP : ∀ k m,0≤P k m)
    (hPsym : ∀ k∈W,∀ m∈W,P k m=P m k)
    (hrow : ∀ k∈W,∑ m∈W,P k m≤S)
    (hh : ∀ k∈W,r k=(∑ m∈W,B k m*d m)+μ k*d k)
    (hsmall : ε^2*S≤κ) :
    d j^2≤4/κ^2*(∑ k∈W,w k^2*r k^2) := by
  have hc := weighted_full_coercivity W w P B d r μ hsym hfull hss hP hPsym hrow hh hsmall
  have he := energy_of_coercive W (fun k => w k^2) d r hκ (fun k _ => sq_nonneg _) hc
  have hj' := Finset.single_le_sum (f := fun k => w k^2*d k^2)
    (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hj
  change w j^2*d j^2≤∑ k∈W,w k^2*d k^2 at hj'
  rw [hwj,one_pow,one_mul] at hj'
  exact hj'.trans he

/-- Same arbitrary-order central rate with coercivity only of the full
averaged operator. Uses the existing certified localization and tail
estimates, without changing the original PSD route. -/
theorem rate_assembly_full (n : ℕ) (j : ℤ) (L : ℕ) (hL : 2≤L)
    {ε M C c κ CB : ℝ} (hε : 0<ε) (hε1 : ε≤1) (hM : 0<M) (hc : 0<c)
    (hLM : c*M≤L) (hκ : 0<κ) (hCB : 0≤CB)
    (B : ℤ → ℤ → ℝ) (d r μ : ℤ → ℝ)
    (hsym : ∀ k∈Finset.Icc (j-L) (j+L),∀ m∈Finset.Icc (j-L) (j+L),B k m=B m k)
    (hfull : FullWindowCoercivity (Finset.Icc (j-L) (j+L)) B μ κ)
    (hdecay : ∀ k m,|B k m|≤CB*((1+|(k:ℝ)-m|)^(3*(n+1)+2))⁻¹)
    (hh : ∀ k∈Finset.Icc (j-L) (j+L),r k=(∑ m∈Finset.Icc (j-L) (j+L),B k m*d m)+μ k*d k)
    (hsmall : ε^2*(((n+2:ℕ):ℝ)^2*CB*Z2)≤κ)
    (hr : ∀ k∈Finset.Icc (j-L) (j+L),
      |r k|≤C*(1/M^(n+1)+((1+Rate514.Dist L j k)^(3*(n+1)))⁻¹)) :
    d j^2≤4/κ^2*(2*C^2*(Ωε ε+2*Z2*((ε*c/2)^(2*(n+1)))⁻¹)/M^(2*(n+1))) := by
  let W := Finset.Icc (j-L) (j+L)
  have hj : j∈W := by
    simp only [W,Finset.mem_Icc]
    constructor <;> linarith [(Nat.cast_nonneg L : (0:ℤ)≤L)]
  have he := centre_full_coercivity W j hj (weightRoot (n+2) ε j) d r μ
    (weightRoot_self _ _ _) B (majorant n CB) hκ hsym hfull
    (correction_majorant n (3*(n+1)+2) (by omega) ε CB hε.le hε1 hCB B hdecay j)
    (fun k m => by unfold majorant; positivity)
    (fun k _ m _ => by unfold majorant; rw [abs_sub_comm])
    (fun k _ => row_majorant_bound W n CB hCB k) hh hsmall
  have hs := residual_sum_order (n+1) (3*(n+1)) (by omega) (by omega) j L hL hε hε1 hM hc hLM r hr
  exact he.trans (mul_le_mul_of_nonneg_left hs (by positivity))

end UniformLanczos.M12CombinedWindowCoercivity
#print axioms UniformLanczos.M12CombinedWindowCoercivity.weighted_full_coercivity
#print axioms UniformLanczos.M12CombinedWindowCoercivity.centre_full_coercivity
#print axioms UniformLanczos.M12CombinedWindowCoercivity.rate_assembly_full
