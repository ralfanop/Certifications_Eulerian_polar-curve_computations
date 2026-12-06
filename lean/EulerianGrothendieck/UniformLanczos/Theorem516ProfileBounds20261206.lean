import UniformLanczos.Theorem516SmoothProfiles20261206
import UniformLanczos.Theorem516BondTaylor20261205

noncomputable section
open Set Finset
open scoped ContDiff
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.ActualProfileRegularity20261205
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.Theorem516SmoothProfiles20261206
open UniformLanczos.Theorem516BondTaylor20261205
namespace UniformLanczos.Theorem516ProfileBounds20261206

/-- The smooth extensions give a single global Taylor constant for
the literal finite profile, independently of the lattice site. -/
theorem extended_global_taylor (b : Profiles) (c : ℝ) (η : ContDiffBump c)
    (hpos : 0<c-η.rOut) (hb : ∀ k,AnalyticOnNhd ℝ (b k) (Set.Ioi 0))
    (N : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ a h : ℝ, 0≤h →
      a ∈ Metric.ball c η.rIn → ∀ m : ℤ,
      |(∑ k ∈ range N,h^k*extended b c η k (a+(m:ℝ)*h)) -
        ∑ q ∈ range N,h^q*bondJet b a q m| ≤ (N:ℝ)*D*h^N*W m^N := by
  choose d hd using fun k : ℕ => extended_derivative_bound b c η hpos hb k (N-k)
  let D := ∑ k ∈ range N,d k
  refine ⟨D,Finset.sum_nonneg (fun k _ => (hd k).1),?_⟩
  intro a h hh ha m
  have hder : ∀ k<N, ∀ x, |iteratedDeriv (N-k) (extended b c η k) x|≤D := by
    intro k hk x
    exact ((hd k).2 x).trans (Finset.single_le_sum
      (fun i _ => (hd i).1) (Finset.mem_range.mpr hk))
  have h := literal_bond_taylor_bound (extended b c η) a h m N hh D
    (Finset.sum_nonneg (fun k _ => (hd k).1))
    (fun k _ => (contDiff_infty.mp (extended_smooth b c η hpos hb k)) (N-k)) hder
  simpa only [extended_jet_agreement b c η a ha] using h

/-- On the entire real line (hence the entire lattice) the extended
finite bonds lie in a single compact subinterval of (0,1/4) for
all sufficiently small h. No pointwise positivity of corrections
is required. -/
theorem extended_bond_uniform_margins (b : Profiles) (c : ℝ) (η : ContDiffBump c)
    (hpos : 0<c-η.rOut) (hb : ∀ k,AnalyticOnNhd ℝ (b k) (Set.Ioi 0))
    (hb0 : EqOn (b 0) leading (Set.Ioi 0)) (n : ℕ) :
    ∃ l u δ : ℝ, 0<l ∧ u<1/4 ∧ 0<δ ∧
      ∀ h : ℝ, 0≤h → h≤δ → ∀ x : ℝ,
        l≤(∑ k ∈ range (n+1),h^k*extended b c η k x) ∧
        (∑ k ∈ range (n+1),h^k*extended b c η k x)≤u := by
  let K := Set.Icc (c-η.rOut) (c+η.rOut)
  have hK : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨c, by dsimp [K]; constructor <;> linarith [η.rOut_pos]⟩
  have hsub : K ⊆ Set.Ioi (0:ℝ) := fun x hx => hpos.trans_le hx.1
  obtain ⟨l,u,hl,hu,hm⟩ := leading_uniform_margins K hK hKne hsub
  let F : ℝ → ℝ := fun y => ∑ k ∈ range n, |b (k+1) y|
  have hF : ContinuousOn F K := by
    unfold F
    exact continuousOn_finset_sum _ (fun k _ => ((hb (k+1)).continuousOn.mono hsub).abs)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hF
  let e := min (l/2) ((1/4-u)/2)
  have he : 0<e := lt_min (by linarith) (by linarith)
  let δ := min 1 (e/(|C|+1))
  have hδ : 0<δ := lt_min zero_lt_one (div_pos he (by positivity))
  refine ⟨l/2,(u+1/4)/2,δ,by linarith,by linarith,hδ,?_⟩
  intro h hh hhδ x
  have hh1 : h≤1 := hhδ.trans (min_le_left _ _)
  have hh2 : h≤e/(|C|+1) := hhδ.trans (min_le_right _ _)
  have hx : retract c η x ∈ K := retract_range c η x
  have hhead : l≤extended b c η 0 x ∧ extended b c η 0 x≤u := by
    unfold extended
    rw [hb0 (hsub hx)]
    exact hm _ hx
  have hF0 : 0≤F (retract c η x) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hFC := hC _ hx
  rw [Real.norm_eq_abs,abs_of_nonneg hF0] at hFC
  let R := ∑ k ∈ range n,h^(k+1)*extended b c η (k+1) x
  have hR : |R|≤e := by
    calc
      _ ≤ ∑ k ∈ range n,|h^(k+1)*extended b c η (k+1) x| := by
        simpa only [R,Real.norm_eq_abs] using
          (norm_sum_le (range n) (fun k => h^(k+1)*extended b c η (k+1) x))
      _ ≤ ∑ k ∈ range n,h*|extended b c η (k+1) x| := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_pow,abs_of_nonneg hh]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa only [pow_one] using (pow_le_pow_of_le_one hh hh1 (show 1≤k+1 by omega))
      _ = h*F (retract c η x) := by unfold F extended; rw [Finset.mul_sum]
      _ ≤ h*|C| := mul_le_mul_of_nonneg_left (hFC.trans (le_abs_self _)) hh
      _ ≤ h*(|C|+1) := mul_le_mul_of_nonneg_left (by linarith) hh
      _ ≤ e := (le_div_iff₀ (by positivity : 0 < |C| + 1)).mp hh2
  have hsplit : (∑ k ∈ range (n+1),h^k*extended b c η k x) =
      R+extended b c η 0 x := by
    rw [Finset.sum_range_succ']
    simp [R]
  rw [hsplit]
  have hr := abs_le.mp hR
  have hel : e≤l/2 := min_le_left _ _
  have heu : e≤(1/4-u)/2 := min_le_right _ _
  exact ⟨by linarith [hhead.1,hr.1],by linarith [hhead.2,hr.2]⟩

end UniformLanczos.Theorem516ProfileBounds20261206
#print axioms UniformLanczos.Theorem516ProfileBounds20261206.extended_global_taylor
#print axioms UniformLanczos.Theorem516ProfileBounds20261206.extended_bond_uniform_margins
