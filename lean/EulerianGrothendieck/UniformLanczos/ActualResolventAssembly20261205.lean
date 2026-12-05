import UniformLanczos.ActualFiniteJetDefect20261205
import UniformLanczos.ActualProfileFreudCancellation20261205
import UniformLanczos.ActualFourierCauchy20261205
import UniformLanczos.ActualUniformAssembly20261205
import UniformLanczos.ActualLogCoefficientExtraction20261204

noncomputable section
open Complex Finset Set
open UniformLanczos.Rate514
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualLocalizedRemainder20261205
open UniformLanczos.ActualFiniteJetDefect20261205
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ActualResolventAssembly20261205

/-- Retain the absolute convergence consequence of the certified
weighted insertion majorant, rather than relying on totalized tsum. -/
theorem weighted_action_summable (K : ℤ → ℤ → ℂ) (u : ℤ → ℝ) (x : ℤ → ℂ)
    (A c B D : ℝ) (p q : ℕ) (hA : 0 ≤ A) (hc : 0 < c)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hK : ∀ i m, ‖K i m‖ ≤ A*Real.exp (-c*d i m))
    (hu : ∀ m, |u m| ≤ B*W m^q)
    (hx : ∀ m, ‖x m‖ ≤ D*W m^p) (i : ℤ) :
    Summable (fun m : ℤ => K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))) := by
  let Q : ℝ := 2*A*B*D*2^(p+q)*W i^(p+q)*C c (p+q)
  have hW (m : ℤ) : 0 ≤ W m := (zero_le_one.trans (W_ge_one m))
  have hWi : 0 ≤ W i := hW i
  have hQ : 0 ≤ Q := by dsimp [Q]; unfold C; positivity
  have hb (m : ℤ) : ‖K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))‖ ≤
      Q*((1+d i m)^2)⁻¹ := by
    have hWm : 0 ≤ W m := hW m
    have hdm : 0 ≤ d i m := d_nonneg i m
    have hu0 : ‖(u m:ℂ)‖ ≤ B*(2*W m)^q := by
      have he : W m ≤ 2*W m := by linarith [hW m]
      have h := (hu m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW m) he q) hB)
      simpa using h
    have hu1 : ‖(u (m+1):ℂ)‖ ≤ B*(2*W m)^q := by
      have h := (hu (m+1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW (m+1)) (W_right m) q) hB)
      simpa using h
    have hx0 : ‖x (m-1)‖ ≤ D*(2*W m)^p :=
      (hx (m-1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW (m-1)) (W_left m) p) hD)
    have hx1 : ‖x (m+1)‖ ≤ D*(2*W m)^p :=
      (hx (m+1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW (m+1)) (W_right m) p) hD)
    have hpair : ‖(u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1)‖ ≤
        2*B*D*(2*W m)^(p+q) := by
      calc
        _ ≤ ‖(u m:ℂ)*x (m-1)‖+‖(u (m+1):ℂ)*x (m+1)‖ := norm_add_le _ _
        _ ≤ (B*(2*W m)^q)*(D*(2*W m)^p)+(B*(2*W m)^q)*(D*(2*W m)^p) := by
          simp only [norm_mul]
          exact add_le_add (mul_le_mul hu0 hx0 (norm_nonneg _) (by positivity))
            (mul_le_mul hu1 hx1 (norm_nonneg _) (by positivity))
        _ = _ := by rw [pow_add]; ring
    have hpow : (2*W m)^(p+q) ≤
        2^(p+q)*W i^(p+q)*(1+d i m)^(p+q) := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [W_transport i m]) _
    have hpref : 0 ≤ 2*A*B*D*2^(p+q)*W i^(p+q) := by positivity
    rw [norm_mul]
    calc
      _ ≤ (A*Real.exp (-c*d i m))*(2*B*D*(2*W m)^(p+q)) :=
        mul_le_mul (hK i m) hpair (norm_nonneg _) (by positivity)
      _ ≤ (A*Real.exp (-c*d i m))*
          (2*B*D*(2^(p+q)*W i^(p+q)*(1+d i m)^(p+q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = (2*A*B*D*2^(p+q)*W i^(p+q))*
          ((1+d i m)^(p+q)*Real.exp (-c*d i m)) := by ring
      _ ≤ (2*A*B*D*2^(p+q)*W i^(p+q))*
          (C c (p+q)*((1+d i m)^2)⁻¹) :=
        mul_le_mul_of_nonneg_left (weighted_exp_bound c _ hc (d_nonneg i m) (p+q)) hpref
      _ = _ := by dsimp [Q]; ring
  have hg : Summable (fun m : ℤ => Q*((1+d i m)^2)⁻¹) :=
    (shifted_envelope_summable i).mul_left Q
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hg


/-- Every insertion in the literal recursive coefficients is summable,
not only the top affine insertion. The remaining localization premise
concerns the frozen kernel, not the recursively defined coefficients. -/
theorem all_insertions_summable {ι : Type*} (b : ι → Profiles)
    (α : ι → ℝ) (z : ι → ℂ) (j : ℤ) (A c B : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B)
    (hK : ∀ s i m, ‖frozenKernel (b s 0 (α s)) (z s) i m‖ ≤
      A*Real.exp (-c*d i m))
    (hBond : ∀ s q m, q ≤ N → |bondJet (b s) (α s) q m| ≤ B*W m^q) :
    ∀ s q k, q ≤ N → 0 < k → k ≤ q → ∀ i : ℤ,
      Summable (fun m : ℤ => frozenKernel (b s 0 (α s)) (z s) i m *
        ((bondJet (b s) (α s) k m:ℂ)*resolventJet (b s) (α s) (z s) (q-k) (m-1) j +
         (bondJet (b s) (α s) k (m+1):ℂ)*resolventJet (b s) (α s) (z s) (q-k) (m+1) j)) := by
  obtain ⟨D,hD,hjet⟩ := actual_jet_growth b α z j A c B N hA hc hB hK hBond
  intro s q k hq hk hkq i
  exact weighted_action_summable
    (frozenKernel (b s 0 (α s)) (z s))
    (bondJet (b s) (α s) k)
    (fun m => resolventJet (b s) (α s) (z s) (q-k) m j)
    A c B D (q-k) k hA hc hB hD (hK s)
    (fun m => hBond s k m (hkq.trans hq))
    (fun m => hjet (q-k) (by omega) s m) i

/-- Assemble the uniform central remainder from the actual finite jet,
the bond Taylor remainder and the exact error identity. No hypothesis
of small operator norm for an unbounded Taylor array is used. -/
theorem actual_central_remainder {ι : Type*}
    (b : ι → Profiles) (α : ι → ℝ) (z : ι → ℂ) (h : ι → ℝ)
    (u r : ι → ℤ → ℝ) (R : ι → ℤ → ℂ)
    (j : ℤ) (A c B T : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hh : ∀ s, h s ∈ Icc (0:ℝ) 1)
    (hK : ∀ s i m, ‖frozenKernel (b s 0 (α s)) (z s) i m‖ ≤
      A*Real.exp (-c*d i m))
    (hBond : ∀ s q m, q ≤ N → |bondJet (b s) (α s) q m| ≤ B*W m^q)
    (hu : ∀ s m, |u s m| ≤ (h s*B)*W m^1)
    (hr : ∀ s m, |r s m| ≤ (B*(h s)^N)*W m^N)
    (hR : ∀ s i, ‖R s i‖ ≤ T)
    (hEq : ∀ s i, R s i-finiteColumn (b s) (α s) (z s) (h s) N j i =
      defectTail (frozenKernel (b s 0 (α s)) (z s)) (r s)
        (fun k => bondJet (b s) (α s) k)
        (fun q m => resolventJet (b s) (α s) (z s) q m j)
        (finiteColumn (b s) (α s) (z s) (h s) N j) (h s) N i +
      localAction (frozenKernel (b s 0 (α s)) (z s)) (u s)
        (fun m => R s m-finiteColumn (b s) (α s) (z s) (h s) N j m) i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s,
      ‖R s 0-finiteColumn (b s) (α s) (z s) (h s) N j 0‖ ≤ L*(h s)^N := by
  obtain ⟨D,hD,hjet⟩ := actual_jet_growth b α z j A c B N hA hc hB hK hBond
  let P : ι → ℤ → ℂ := fun s => finiteColumn (b s) (α s) (z s) (h s) N j
  let K : ι → Kernel := fun s => frozenKernel (b s 0 (α s)) (z s)
  let E : ι → ℤ → ℂ := fun s i => R s i-P s i
  let e : ι → ℤ → ℂ := fun s => defectTail (K s) (r s)
    (fun k => bondJet (b s) (α s) k)
    (fun q m => resolventJet (b s) (α s) (z s) q m j) (P s) (h s) N
  let D0 : ℝ := T+(N:ℝ)*D
  let D1 : ℝ := rowFactor A c N N*B*((N:ℝ)*D+(N:ℝ)^2*D)
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hD1 : 0 ≤ D1 := by
    have hrow := rowFactor_nonneg hA hc N N
    dsimp [D1]
    positivity
  have hP (s : ι) (i : ℤ) : ‖P s i‖ ≤ (N:ℝ)*D*W i^N :=
    finite_column_growth (b s) (α s) (z s) (h s) D N i j (hh s) hD
      (fun q hq => hjet q hq.le s i)
  have hE (s : ι) (i : ℤ) : ‖E s i‖ ≤ D0*W i^(2*N) := by
    have hw : 1 ≤ W i := W_ge_one i
    have hwi : 0 ≤ W i := zero_le_one.trans hw
    have hwp : W i^N ≤ W i^(2*N) := pow_le_pow_right₀ hw (by omega)
    have hwo : (1:ℝ) ≤ W i^(2*N) := one_le_pow₀ hw
    have hND : 0 ≤ (N:ℝ)*D := by positivity
    change ‖R s i-P s i‖ ≤ _
    calc
      _ ≤ ‖R s i‖+‖P s i‖ := norm_sub_le _ _
      _ ≤ T+(N:ℝ)*D*W i^N := add_le_add (hR s i) (hP s i)
      _ ≤ T*W i^(2*N)+(N:ℝ)*D*W i^(2*N) := by
        apply add_le_add
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hwo hT
        · exact mul_le_mul_of_nonneg_left hwp hND
      _ = _ := by dsimp [D0]; ring
  have he (s : ι) (i : ℤ) : ‖e s i‖ ≤ D1*(h s)^N*W i^(2*N) := by
    exact actual_defect_tail_bound (K s) (r s)
      (fun k => bondJet (b s) (α s) k)
      (fun q m => resolventJet (b s) (α s) (z s) q m j) (P s)
      (h s) A c B D ((N:ℝ)*D) N i (hh s) hA hc hB hD (by positivity)
      (hK s) (hr s)
      (fun k hk m => (hBond s k m hk.le).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_ge_one m) hk.le) hB))
      (fun q hq m => (hjet q hq.le s m).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_ge_one m) hq.le) hD))
      (hP s)
  exact localized_error_iteration h K u E e A c B D0 D1 N (2*N) 1
    hA hc hB hD0 hD1 hh hK hu hE he hEq

end UniformLanczos.ActualResolventAssembly20261205
#print axioms UniformLanczos.ActualResolventAssembly20261205.weighted_action_summable
#print axioms UniformLanczos.ActualResolventAssembly20261205.all_insertions_summable
#print axioms UniformLanczos.ActualResolventAssembly20261205.actual_central_remainder
