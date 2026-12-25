import M15_Jost540_NormalizedPotential
import M15_Jost540_ParityOperator

/-! All normalized integer orders on the genuine complex L²/H² space.
The angular term is included for arbitrary nonnegative mass and angular
momentum, and the even/odd sectors reduce the Hamiltonian. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace M15.Normalized.Generator
open M15.ClosedForm
variable (g : Generator)

def Hamiltonian (c : ℝ) : HC →ₗ.[ℂ] HC :=
  schrodingerC (g.potential c) (g.C*(1+4*|c|)) (g.potential_cont c) (g.potential_bound c)

theorem Hamiltonian_selfadjoint (c : ℝ) : IsSelfAdjoint (g.Hamiltonian c) := schrodingerC_selfadjoint _ _ _ _
theorem Hamiltonian_dense (c : ℝ) : Dense ((g.Hamiltonian c).domain : Set HC) := schrodingerC_dense _ _ _ _
theorem Hamiltonian_closed (c : ℝ) : IsClosed ((g.Hamiltonian c).graph : Set (HC × HC)) :=
  schrodingerC_closed _ _ _ _
theorem Hamiltonian_H2 (c : ℝ) : ((g.Hamiltonian c).domain : Set HC) = SobolevH2C :=
  schrodingerC_domain_H2 _ _ _ _
theorem Hamiltonian_common_domain (c t : ℝ) : (g.Hamiltonian c).domain = (g.Hamiltonian t).domain :=
  schrodingerC_common_domain _ _ _ _ _ _ _ _
theorem Hamiltonian_distribution_domain (c : ℝ) (u : HC) :
    u ∈ (g.Hamiltonian c).domain ↔ ∃ df ddf : HC,
    (∀ b : ℝ → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ x, b x*df x)+(∫ x, deriv b x*u x)=0) ∧
    (∀ b : ℝ → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ x, b x*ddf x)+(∫ x, deriv b x*df x)=0) :=
  schrodingerC_distribution_domain _ _ _ _ u

def potentialOperator (c : ℝ) : HC →L[ℂ] HC :=
  multiplierC (g.potential c) (g.C*(1+4*|c|)) (g.potential_cont c) (g.potential_bound c)
theorem potentialOperator_ae (c : ℝ) (f : HC) :
    g.potentialOperator c f =ᵐ[volume] fun x => (g.potential c x:ℂ)*f x :=
  multiplierC_ae _ _ _ _ f
theorem Hamiltonian_action (c : ℝ) (u : (g.Hamiltonian c).domain)
    (df ddf : HC) (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    g.Hamiltonian c u = -ddf+g.potentialOperator c u.val :=
  schrodingerC_weak_action _ _ _ _ u df ddf h1 h2
theorem Hamiltonian_action_ae (c : ℝ) (u : (g.Hamiltonian c).domain)
    (df ddf : HC) (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    g.Hamiltonian c u =ᵐ[volume] fun x => -ddf x+(g.potential c x:ℂ)*u.val x := by
  rw [g.Hamiltonian_action c u df ddf h1 h2]
  filter_upwards [Lp.coeFn_add (-ddf) (g.potentialOperator c u.val),Lp.coeFn_neg ddf,
    g.potentialOperator_ae c u.val] with x hx hneg hp
  simp only [Pi.add_apply,Pi.neg_apply] at hx hneg
  rw [hx,hneg,hp]
theorem Hamiltonian_energy (c : ℝ) (u : (g.Hamiltonian c).domain)
    (df ddf : HC) (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    (⟪u.val,g.Hamiltonian c u⟫_ℂ).re = ‖df‖^2+(⟪u.val,g.potentialOperator c u.val⟫_ℂ).re :=
  schrodingerC_form_identity _ _ _ _ u df ddf h1 h2
theorem Hamiltonian_lower (c : ℝ) (u : (g.Hamiltonian c).domain) :
    -(g.C*(1+4*|c|))*‖u.val‖^2 ≤ (⟪g.Hamiltonian c u,u.val⟫_ℂ).re :=
  schrodingerC_lower_bound _ _ _ _ u
theorem Hamiltonian_reflection (c : ℝ) (u : (g.Hamiltonian c).domain) :
    ∃ z : (g.Hamiltonian c).domain, z.val = reflection u.val ∧
      g.Hamiltonian c z = reflection (g.Hamiltonian c u) :=
  ⟨reflectDomain _ _ _ _ u,rfl,reflection_schrodingerC _ _ _ _ (g.potential_even c) u⟩
theorem Hamiltonian_even (c : ℝ) (u : (g.Hamiltonian c).domain) :
    ∃ z : (g.Hamiltonian c).domain, z.val = evenPart u.val ∧
      g.Hamiltonian c z = evenPart (g.Hamiltonian c u) :=
  ⟨⟨evenPart u.val,evenPart_domain _ _ _ _ u⟩,rfl,schrodingerC_evenPart _ _ _ _ (g.potential_even c) u⟩
theorem Hamiltonian_odd (c : ℝ) (u : (g.Hamiltonian c).domain) :
    ∃ z : (g.Hamiltonian c).domain, z.val = oddPart u.val ∧
      g.Hamiltonian c z = oddPart (g.Hamiltonian c u) :=
  ⟨⟨oddPart u.val,oddPart_domain _ _ _ _ u⟩,rfl,schrodingerC_oddPart _ _ _ _ (g.potential_even c) u⟩

def angularPotential (c : ℝ) (l : ℕ) (m x : ℝ) : ℝ :=
  g.potential c x + ((l:ℝ)*((l:ℝ)+1))/g.r x^2 + m^2

theorem angularPotential_cont (c : ℝ) (l : ℕ) (m : ℝ) : Continuous (g.angularPotential c l m) :=
  (g.potential_cont c |>.add (continuous_const.div (g.r_cont.pow 2)
    (fun _ => pow_ne_zero _ (g.r_pos _).ne'))).add continuous_const

theorem angularPotential_even (c : ℝ) (l : ℕ) (m x : ℝ) : g.angularPotential c l m (-x) = g.angularPotential c l m x := by
  simp [angularPotential,g.potential_even,g.r_even]

theorem angularPotential_bound (c : ℝ) (l : ℕ) (m x : ℝ) :
    |g.angularPotential c l m x| ≤ g.C*(1+4*|c|)+(l:ℝ)*((l:ℝ)+1)+m^2 := by
  have hl : 0 ≤ (l:ℝ)*((l:ℝ)+1) := by positivity
  have hd : 1 ≤ g.r x^2 := one_le_pow₀ (g.r_ge_one x)
  have he := div_le_self hl hd
  have hn : 0 ≤ ((l:ℝ)*((l:ℝ)+1))/g.r x^2 + m^2 := by positivity
  unfold angularPotential
  calc
    _ = |g.potential c x+(((l:ℝ)*((l:ℝ)+1))/g.r x^2+m^2)| := by ring_nf
    _ ≤ |g.potential c x|+|((l:ℝ)*((l:ℝ)+1))/g.r x^2+m^2| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg hn]; linarith [g.potential_bound c x]

def angularHamiltonian (c : ℝ) (l : ℕ) (m : ℝ) : HC →ₗ.[ℂ] HC :=
  schrodingerC (g.angularPotential c l m) (g.C*(1+4*|c|)+(l:ℝ)*((l:ℝ)+1)+m^2)
    (g.angularPotential_cont c l m) (g.angularPotential_bound c l m)

theorem angularHamiltonian_selfadjoint (c : ℝ) (l : ℕ) (m : ℝ) : IsSelfAdjoint (g.angularHamiltonian c l m) :=
  schrodingerC_selfadjoint _ _ _ _
theorem angularHamiltonian_H2 (c : ℝ) (l : ℕ) (m : ℝ) : ((g.angularHamiltonian c l m).domain : Set HC) = SobolevH2C :=
  schrodingerC_domain_H2 _ _ _ _
theorem angularHamiltonian_same_domain (c : ℝ) (l : ℕ) (m : ℝ) :
    (g.angularHamiltonian c l m).domain = (g.Hamiltonian c).domain :=
  schrodingerC_common_domain _ _ _ _ _ _ _ _

end M15.Normalized.Generator
