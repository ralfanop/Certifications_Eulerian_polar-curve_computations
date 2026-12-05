import UniformLanczos.Theorem516FrozenInverse20261205
import UniformLanczos.ActualJetConvolution20261205

noncomputable section
open Complex Finset Set
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualFiniteJetDefect20261205
open UniformLanczos.ActualResolventAssembly20261205
open UniformLanczos.ActualJetConvolution20261205
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ResolventChainLocalization20261129
open M12BilateralJacobi M12AnalyticResolvent
namespace UniformLanczos.Theorem516DefectIdentity20261205

def term (K : Kernel) (u : ℤ → ℝ) (x : ℤ → ℂ) (i m : ℤ) : ℂ :=
  K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))

/-- Apply the finite-sum interchange theorem to a literal bond action. -/
theorem action_column_sum (K : Kernel) (u : ℤ → ℝ) (x : ℕ → ℤ → ℂ)
    (c : ℕ → ℂ) (s : Finset ℕ) (i : ℤ)
    (hs : ∀ q ∈ s, Summable (term K u (x q) i)) :
    localAction K u (fun m => ∑ q ∈ s,c q*x q m) i =
      ∑ q ∈ s,c q*localAction K u (x q) i := by
  change (∑' m : ℤ, term K u (fun l => ∑ q ∈ s,c q*x q l) i m) =
    ∑ q ∈ s,c q*(∑' m : ℤ, term K u (x q) i m)
  calc
    _ = ∑' m : ℤ, ∑ q ∈ s,c q*term K u (x q) i m := by
      apply tsum_congr
      intro m
      unfold term
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = ∑ q ∈ s,∑' m : ℤ,c q*term K u (x q) i m :=
      Summable.tsum_finsetSum (fun q hq => (hs q hq).mul_left (c q))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [tsum_mul_left]

theorem action_bond_sum (K : Kernel) (u r : ℤ → ℝ) (L : ℕ → ℤ → ℝ)
    (x : ℤ → ℂ) (c : ℕ → ℝ) (s : Finset ℕ) (i : ℤ)
    (hu : ∀ m, u m=r m+∑ k ∈ s,c k*L k m)
    (hr : Summable (term K r x i))
    (hs : ∀ k ∈ s, Summable (term K (L k) x i)) :
    localAction K u x i = localAction K r x i+
      ∑ k ∈ s,(c k:ℂ)*localAction K (L k) x i := by
  have hscaled : ∀ k ∈ s, Summable (fun m : ℤ => (c k:ℂ)*term K (L k) x i m) :=
    fun k hk => (hs k hk).mul_left _
  have hf : Summable (fun m : ℤ => ∑ k ∈ s,(c k:ℂ)*term K (L k) x i m) :=
    summable_finset_sum _ hscaled
  change (∑' m : ℤ,term K u x i m) =
    (∑' m : ℤ,term K r x i m)+
      ∑ k ∈ s,(c k:ℂ)*(∑' m : ℤ,term K (L k) x i m)
  calc
    _ = ∑' m : ℤ,term K r x i m+∑ k ∈ s,(c k:ℂ)*term K (L k) x i m := by
      apply tsum_congr
      intro m
      unfold term
      rw [hu m,hu (m+1)]
      push_cast
      simp only [add_mul,Finset.sum_mul,Finset.mul_sum]
      rw [show K i m*(↑(r m)*x (m-1)+↑(r (m+1))*x (m+1)) +
          ∑ k ∈ s, (c k:ℂ)*(K i m*((L k m:ℂ)*x (m-1)+(L k (m+1):ℂ)*x (m+1))) =
          K i m*(↑(r m)*x (m-1)+↑(r (m+1))*x (m+1)) +
            K i m*((∑ k ∈ s,(c k:ℂ)*(L k m:ℂ)*x (m-1))+
              ∑ k ∈ s,(c k:ℂ)*(L k (m+1):ℂ)*x (m+1)) by
          congr 1
          rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring]
      ring
    _ = (∑' m : ℤ,term K r x i m)+
          ∑' m : ℤ,∑ k ∈ s,(c k:ℂ)*term K (L k) x i m :=
      hr.tsum_add hf
    _ = _ := by
      rw [Summable.tsum_finsetSum hscaled]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [tsum_mul_left]

theorem action_column_sub (K : Kernel) (u : ℤ → ℝ) (R P : ℤ → ℂ) (i : ℤ)
    (hR : Summable (term K u R i)) (hP : Summable (term K u P i)) :
    localAction K u (fun m => R m-P m) i =
      localAction K u R i-localAction K u P i := by
  change (∑' m : ℤ,term K u (fun l => R l-P l) i m) =
    (∑' m : ℤ,term K u R i m)-(∑' m : ℤ,term K u P i m)
  rw [← hR.tsum_sub hP]
  apply tsum_congr
  intro m
  unfold term
  ring

/-- Exact defect identity using the actual resolvent, after ordinary
Taylor expansion of the bonds. The high-degree tail is the literal
one already estimated in the preceding certified module. -/
theorem actual_defect_identity (b : Profiles) (α : ℝ) (z : ℂ)
    (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 1/2) (v : Bonds)
    (h : ℝ) (N : ℕ) (hN : 0 < N) (r : ℤ → ℝ) (i j : ℤ)
    (haeq : a=b 0 α)
    (hsym : ∀ t : ℝ, z ≠ ((2*a*Real.cos t:ℝ):ℂ))
    (h0 : z ∈ resolventSet ℂ (J (frozenBonds a ha ha2)))
    (h1 : z ∈ resolventSet ℂ (J v))
    (hTaylor : ∀ m : ℤ, v.1 m-a =
      r m+∑ k ∈ range N,if 0 < k then h^k*bondJet b α k m else 0)
    (A c B D T E : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hK : ∀ k m, ‖frozenKernel a z k m‖ ≤ A*Real.exp (-c*d k m))
    (hU : ∀ m, |v.1 m-a| ≤ B*W m^N)
    (hRemainder : ∀ m, |r m| ≤ B*W m^N)
    (hBond : ∀ k < N, ∀ m, |bondJet b α k m| ≤ B*W m^N)
    (hJet : ∀ q < N, ∀ m, ‖resolventJet b α z q m j‖ ≤ D*W m^N)
    (hCol : ∀ m, ‖finiteColumn b α z h N j m‖ ≤ E*W m^N)
    (hRes : ∀ m, ‖entry (resolvent (J v) z) m j‖ ≤ T) :
    entry (resolvent (J v) z) i j-finiteColumn b α z h N j i =
      defectTail (frozenKernel a z) r (bondJet b α ·)
        (fun q m => resolventJet b α z q m j)
        (finiteColumn b α z h N j) h N i +
        localAction (frozenKernel a z) (fun m => v.1 m-a)
          (fun m => entry (resolvent (J v) z) m j-finiteColumn b α z h N j m) i := by
  let K := frozenKernel a z
  let u := fun m : ℤ => v.1 m-a
  let R := fun m : ℤ => entry (resolvent (J v) z) m j
  let P := finiteColumn b α z h N j
  let L := fun k => bondJet b α k
  let H := fun q m => resolventJet b α z q m j
  let w := fun k : ℕ => if 0 < k then h^k else 0
  have hsum (g : ℤ → ℝ) (x : ℤ → ℂ) (D' : ℝ) (p : ℕ)
      (hD' : 0 ≤ D') (hg : ∀ m, |g m| ≤ B*W m^N)
      (hx : ∀ m, ‖x m‖ ≤ D'*W m^p) :
      Summable (term K g x i) :=
    weighted_action_summable K g x A c B D' p N hA hc hB hD' hK hg hx i
  have hR : Summable (term K u R i) := hsum u R T 0 hT hU
    (fun m => by simpa using hRes m)
  have hP : Summable (term K u P i) := hsum u P E N hE hU hCol
  have hrP : Summable (term K r P i) := hsum r P E N hE hRemainder hCol
  have hLP : ∀ k ∈ range N,Summable (term K (L k) P i) :=
    fun k hk => hsum (L k) P E N hE (hBond k (mem_range.mp hk)) hCol
  have hLH : ∀ k ∈ range N,∀ q ∈ range N,Summable (term K (L k) (H q) i) :=
    fun k hk q hq => hsum (L k) (H q) D N hD
      (hBond k (mem_range.mp hk)) (hJet q (mem_range.mp hq))
  have hu : ∀ m, u m=r m+∑ k ∈ range N,w k*L k m := by
    intro m
    rw [hTaylor m]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    by_cases he : 0 < k <;> simp [w,L,he]
  have hsplit := action_bond_sum K u r L P w (range N) i hu hrP hLP
  have hcols (k : ℕ) (hk : k ∈ range N) :
      localAction K (L k) P i =
        ∑ q ∈ range N,(h:ℂ)^q*localAction K (L k) (H q) i :=
    action_column_sum K (L k) H (fun q => (h:ℂ)^q) (range N) i (hLH k hk)
  have hproducts :
      (∑ k ∈ range N,(w k:ℂ)*localAction K (L k) P i) =
        ∑ k ∈ range N,∑ q ∈ range N,
          if 0 < k then insertionTerm b α z h i j k q else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcols k hk,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases he : 0 < k
    · simp only [w,if_pos he,Complex.ofReal_pow]
      unfold insertionTerm
      rw [← haeq,pow_add]
      dsimp [K,L,H]
      ring
    · simp [w,he]
  have hfull := finite_column_full_decomposition b α z h N i j hN
  rw [hproducts,hfull] at hsplit
  have hactual := actual_resolvent_column_identity a ha ha2 v z hsym h0 h1 i j
  have hsub := action_column_sub K u R P i hR hP
  change R i = K i j+localAction K u R i at hactual
  have htail :
      (∑ k ∈ range N,∑ q ∈ range N,
        if 0 < k ∧ N ≤ k+q then insertionTerm b α z h i j k q else 0) =
      ∑ k ∈ range N,∑ q ∈ range N,
        if 0 < k ∧ N ≤ k+q then (h:ℂ)^(k+q)*localAction K (L k) (H q) i else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro q hq
    unfold insertionTerm
    rw [← haeq]
  rw [htail,← haeq] at hsplit
  change R i-P i = defectTail K r L H P h N i+
    localAction K u (fun m => R m-P m) i
  rw [hsub]
  unfold defectTail
  rw [hactual,hsplit]
  ring

end UniformLanczos.Theorem516DefectIdentity20261205
#print axioms UniformLanczos.Theorem516DefectIdentity20261205.action_column_sum
#print axioms UniformLanczos.Theorem516DefectIdentity20261205.action_bond_sum
#print axioms UniformLanczos.Theorem516DefectIdentity20261205.action_column_sub
#print axioms UniformLanczos.Theorem516DefectIdentity20261205.actual_defect_identity
