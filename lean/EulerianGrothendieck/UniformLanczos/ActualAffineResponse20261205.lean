import UniformLanczos.ActualProfilePhiDerivative20261204

noncomputable section
open Complex Finset Filter Set MeasureTheory
open scoped Topology
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualProfilePhiDerivative20261204
namespace UniformLanczos.ActualAffineResponse20261205

/-- All lower insertions cancel when only the new profile can change. -/
theorem resolvent_top_last (b c : Profiles) (α : ℝ) (z : ℂ)
    (n : ℕ) (i j : ℤ) (h : ∀ k < n+1, b k = c k) :
    resolventJet b α z (n+1) i j - resolventJet c α z (n+1) i j =
      resolventStep b α z (n+1) (frozenKernel (b 0 α) z) i j -
      resolventStep c α z (n+1) (frozenKernel (c 0 α) z) i j := by
  rw [resolventJet,resolventJet,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (Fin.last n)]
  · have hlast : (Fin.last n).val = n := rfl
    simp only [hlast,Nat.sub_self,resolvent_zero]
  · intro k hk hne
    have hklt : k.val < n := by
      have hk' := k.isLt
      by_contra! hn
      apply hne
      apply Fin.ext
      change k.val = n
      omega
    have h0 := h 0 (by omega)
    rw [resolvent_prefix b c α z (n-k.val) (fun l hl => h l (by omega))]
    apply sub_eq_zero.mpr
    unfold resolventStep
    rw [h0]
    apply tsum_congr
    intro m
    rw [bond_prefix b c α (k.val+1) m (fun l hl => h l (by omega)),
      bond_prefix b c α (k.val+1) (m+1) (fun l hl => h l (by omega))]
  · intro hne
    exact (hne (Finset.mem_univ _)).elim

def topTerm (b : Profiles) (α : ℝ) (z : ℂ) (q : ℕ)
    (i j m : ℤ) : ℂ :=
  frozenKernel (b 0 α) z i m *
    ((bondJet b α q m:ℂ) * frozenKernel (b 0 α) z (m-1) j +
     (bondJet b α q (m+1):ℂ) * frozenKernel (b 0 α) z (m+1) j)

/-- Entry of R_0(S+S*)R_0, written using the manuscript kernel. -/
def shiftResponse (a : ℝ) (z : ℂ) (i j : ℤ) : ℂ :=
  ∑' m : ℤ, frozenKernel a z i m *
    (frozenKernel a z (m-1) j + frozenKernel a z (m+1) j)

theorem top_step_difference (b c : Profiles) (α : ℝ) (z : ℂ)
    (q : ℕ) (i j : ℤ) (hq : 0 < q) (h : ∀ k < q, b k = c k)
    (hb : Summable (topTerm b α z q i j))
    (hc : Summable (topTerm c α z q i j)) :
    resolventStep b α z q (frozenKernel (b 0 α) z) i j -
      resolventStep c α z q (frozenKernel (c 0 α) z) i j =
      ((b q α - c q α : ℝ):ℂ) * shiftResponse (b 0 α) z i j := by
  change (∑' m, topTerm b α z q i j m) -
    (∑' m, topTerm c α z q i j m) = _
  rw [← hb.tsum_sub hc]
  unfold shiftResponse
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  have h0 := h 0 hq
  have hm : (bondJet b α q m:ℂ) - (bondJet c α q m:ℂ) =
      ((b q α - c q α : ℝ):ℂ) := by
    exact_mod_cast (bond_top_linear b c α q m h)
  have hm' : (bondJet b α q (m+1):ℂ) - (bondJet c α q (m+1):ℂ) =
      ((b q α - c q α : ℝ):ℂ) := by
    exact_mod_cast (bond_top_linear b c α q (m+1) h)
  unfold topTerm
  rw [h0]
  calc
    _ = frozenKernel (c 0 α) z i m *
      (((bondJet b α q m:ℂ) - (bondJet c α q m:ℂ)) *
        frozenKernel (c 0 α) z (m-1) j +
       ((bondJet b α q (m+1):ℂ) - (bondJet c α q (m+1):ℂ)) *
        frozenKernel (c 0 α) z (m+1) j) := by ring
    _ = _ := by rw [hm,hm']; ring

/-- The literal recursive resolvent jet is affine in its top coefficient.
Summability is explicit here; the contour localization theorem supplies it. -/
theorem resolvent_top_affine (b c : Profiles) (α : ℝ) (z : ℂ)
    (n : ℕ) (i j : ℤ) (h : ∀ k < n+1, b k = c k)
    (hb : Summable (topTerm b α z (n+1) i j))
    (hc : Summable (topTerm c α z (n+1) i j)) :
    resolventJet b α z (n+1) i j - resolventJet c α z (n+1) i j =
      ((b (n+1) α - c (n+1) α : ℝ):ℂ) * shiftResponse (b 0 α) z i j := by
  rw [resolvent_top_last b c α z n i j h]
  exact top_step_difference b c α z (n+1) i j (by omega) h hb hc

/-- Quarter-period expression of the constant-bond response A.
The Fourier identification with the contour entry is a separate obligation. -/
def quarterResponse (b : ℝ) : ℝ :=
  (2/Real.pi) * ∫ θ in (0:ℝ)..(Real.pi/2),
    UniformLanczos.Ip (2*b*Real.sin θ)*Real.sin θ

theorem quarter_response_mass (b : ℝ) :
    b * quarterResponse b = UniformLanczos.Profile.H (2*b) := by
  unfold quarterResponse UniformLanczos.Profile.H UniformLanczos.Hint
  calc
    _ = (1/Real.pi) * ((2*b) * ∫ θ in (0:ℝ)..(Real.pi/2),
      UniformLanczos.Ip (2*b*Real.sin θ)*Real.sin θ) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ hθ
      ring

/-- Differentiate the literal MRS normalization, using the previously
certified differentiation of Phi, not a second proof under the integral. -/
theorem quarter_response_slope {b : ℝ} (hb : 0 < b) (hb2 : 2*b < 1/2) :
    quarterResponse b + b * deriv quarterResponse b =
      2 * deriv UniformLanczos.Profile.H (2*b) := by
  have hH : HasDerivAt UniformLanczos.Profile.H
      (deriv UniformLanczos.Profile.H (2*b)) (2*b) :=
    (phi_hasDerivAt (by linarith : 0 < 2*b) hb2).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun u : ℝ => 2*u) 2 b := by
    simpa using (hasDerivAt_id b).const_mul (2:ℝ)
  have hcomp := hH.comp b hlin
  change HasDerivAt (fun u : ℝ => UniformLanczos.Profile.H (2*u))
    (deriv UniformLanczos.Profile.H (2*b)*2) b at hcomp
  have he : quarterResponse =ᶠ[𝓝 b]
      (fun u : ℝ => UniformLanczos.Profile.H (2*u)/u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hb] with u hu
    apply (eq_div_iff (ne_of_gt hu)).2
    rw [← quarter_response_mass]
    ring
  have hA : HasDerivAt quarterResponse (deriv quarterResponse b) b :=
    ((hcomp.div (hasDerivAt_id b) hb.ne').congr_of_eventuallyEq he).differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun u : ℝ => u*quarterResponse u)
      (1*quarterResponse b+b*deriv quarterResponse b) b :=
    (hasDerivAt_id b).mul hA
  have heq : (fun u : ℝ => u*quarterResponse u) =
      (fun u : ℝ => UniformLanczos.Profile.H (2*u)) :=
    funext quarter_response_mass
  rw [heq] at hp
  have hh := hp.deriv.symm.trans hcomp.deriv
  linarith

end UniformLanczos.ActualAffineResponse20261205
#print axioms UniformLanczos.ActualAffineResponse20261205.resolvent_top_last
#print axioms UniformLanczos.ActualAffineResponse20261205.top_step_difference
#print axioms UniformLanczos.ActualAffineResponse20261205.resolvent_top_affine
#print axioms UniformLanczos.ActualAffineResponse20261205.quarter_response_mass
#print axioms UniformLanczos.ActualAffineResponse20261205.quarter_response_slope
