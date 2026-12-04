import UniformLanczos.ActualProfilePolynomial20261202
import UniformLanczos.ActualCanonicalDerivativeCoefficients20261204
import UniformLanczos.ComplexResolventChain20261202

noncomputable section
open Complex Finset MeasureTheory
namespace UniformLanczos.ActualFormalJacobiJets20261204

abbrev Profiles := ℕ → ℝ → ℝ
abbrev Kernel := ℤ → ℤ → ℂ

/-- Eq. (ul-high-L): actual Taylor jet of the varying bond at site m. -/
def bondJet (b : Profiles) (α : ℝ) (q : ℕ) (m : ℤ) : ℝ :=
  ∑ k ∈ range (q+1),
    (m:ℝ)^(q-k)/((q-k).factorial:ℝ)*iteratedDeriv (q-k) (b k) α

def formalArray (b : Profiles) (α : ℝ) (q : ℕ) (i j : ℤ) : ℂ :=
  if j=i-1 then (bondJet b α q i:ℂ)
  else if i=j-1 then (bondJet b α q j:ℂ) else 0

theorem bond_zero (b : Profiles) (α : ℝ) (m : ℤ) :
    bondJet b α 0 m=b 0 α := by simp [bondJet]

theorem bond_prefix (b c : Profiles) (α : ℝ) (q : ℕ) (m : ℤ)
    (h : ∀ k≤q,b k=c k) : bondJet b α q m=bondJet c α q m := by
  unfold bondJet
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (by have := mem_range.mp hk; omega)]

/-- The new unknown has coefficient one and is independent of m. -/
theorem bond_top_linear (b c : Profiles) (α : ℝ) (q : ℕ) (m : ℤ)
    (h : ∀ k<q,b k=c k) :
    bondJet b α q m-bondJet c α q m=b q α-c q α := by
  unfold bondJet
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  have he : (∑ k ∈ range q,
      (m:ℝ)^(q-k)/((q-k).factorial:ℝ)*iteratedDeriv (q-k) (b k) α)=
      ∑ k ∈ range q,(m:ℝ)^(q-k)/((q-k).factorial:ℝ)*iteratedDeriv (q-k) (c k) α := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k (mem_range.mp hk)]
  rw [he]
  simp <;> ring

theorem array_symmetric (b : Profiles) (α : ℝ) (q : ℕ) (i j : ℤ) :
    formalArray b α q i j=formalArray b α q j i := by
  unfold formalArray
  by_cases h : j=i-1
  · have h' : ¬ i=j-1 := by omega
    rw [if_pos h, if_neg h', if_pos h]
  · by_cases h' : i=j-1
    · rw [if_neg h, if_pos h', if_pos h']
    · rw [if_neg h, if_neg h', if_neg h', if_neg h]

/-- Literal Fourier kernel of the frozen constant-bond resolvent.
The proof identifying this integral with the operator inverse on a
separated contour is a subsequent analytic theorem. -/
def frozenKernel (b : ℝ) (z : ℂ) (i j : ℤ) : ℂ :=
  ((2*Real.pi:ℝ):ℂ)⁻¹*
    ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (((i-j:ℤ):ℂ)*(θ:ℂ)*I)/(z-((2*b*Real.cos θ:ℝ):ℂ))

/-- Sparse multiplication by L_k followed by R_0. The two bond
terms are exactly the two nonzero entries of each row of L_k. -/
def resolventStep (b : Profiles) (α : ℝ) (z : ℂ) (k : ℕ) (H : Kernel) : Kernel :=
  fun i j => ∑' m : ℤ, frozenKernel (b 0 α) z i m *
    ((bondJet b α k m:ℂ)*H (m-1) j+
      (bondJet b α k (m+1):ℂ)*H (m+1) j)

/-- Eq. (ul-high-resolvent), coefficientwise. The infinite sums are
literal; their convergence on the common contour is audited separately. -/
def resolventJet (b : Profiles) (α : ℝ) (z : ℂ) : (q : ℕ) → Kernel
  | 0 => frozenKernel (b 0 α) z
  | q+1 => fun i j => ∑ k : Fin (q+1),
      resolventStep b α z (k.val+1) (resolventJet b α z (q-k.val)) i j
termination_by q => q
decreasing_by omega

theorem resolvent_zero (b : Profiles) (α : ℝ) (z : ℂ) :
    resolventJet b α z 0=frozenKernel (b 0 α) z := by rw [resolventJet]

theorem resolvent_prefix (b c : Profiles) (α : ℝ) (z : ℂ) (q : ℕ)
    (h : ∀ k≤q,b k=c k) :
    resolventJet b α z q=resolventJet c α z q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    cases q with
    | zero => simp [resolventJet,h 0 le_rfl]
    | succ q =>
      funext i j
      rw [resolventJet,resolventJet]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : q-k.val<q+1 := by omega
      rw [ih (q-k.val) hlt (fun l hl => h l (by omega))]
      unfold resolventStep
      rw [h 0 (by omega)]
      apply tsum_congr
      intro m
      have hk' : k.val+1≤q+1 := by have := k.isLt; omega
      rw [bond_prefix b c α (k.val+1) m (fun l hl => h l (hl.trans hk')),
        bond_prefix b c α (k.val+1) (m+1) (fun l hl => h l (hl.trans hk'))]

/-- Eq. (ul-high-G), using a parametrized, positively oriented contour.
The coefficient functions f are the complex extensions of the real
canonical potential coefficients, and are supplied explicitly. -/
def contourG (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (b : Profiles) (α : ℝ) (q : ℕ) : ℂ :=
  (2*(Real.pi:ℂ)*I)⁻¹*
    ∫ t in (0:ℝ)..1,
      (∑ k ∈ range (q+1), f k (γ α t)*
        resolventJet b α (γ α t) (q-k) 0 (-1))*deriv (γ α) t

theorem contour_prefix (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ)
    (b c : Profiles) (α : ℝ) (q : ℕ) (h : ∀ k≤q,b k=c k) :
    contourG f γ b α q=contourG f γ c α q := by
  unfold contourG
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  apply congrArg (fun w : ℂ => w * deriv (γ α) t)
  apply Finset.sum_congr rfl
  intro k hk
  rw [resolvent_prefix b c α (γ α t) (q-k) (fun l hl => h l (by omega))]

end UniformLanczos.ActualFormalJacobiJets20261204
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.bond_zero
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.bond_prefix
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.bond_top_linear
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.array_symmetric
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.resolvent_zero
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.resolvent_prefix
#print axioms UniformLanczos.ActualFormalJacobiJets20261204.contour_prefix
