import M15_Jost540_WeakDomain

/-! Exact dependence of the concrete pair of signed Hamiltonians on the coupling.
Both act on the same weak second-derivative domain. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

def secondDerivativeDomain : Set H :=
  {f | ∃ df ddf : H, (f,df) ∈ closedGraph ∧ WeakDerivative df ddf}

theorem schrodinger_domain_eq (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V)
    (hC : ∀ x, |V x| ≤ C) :
    ((schrodinger V C hV hC).domain : Set H) = secondDerivativeDomain := by
  ext f
  exact schrodinger_domain_iff_two_derivatives V C hV hC f

theorem schrodinger_common_domain (V W : ℝ → ℝ) (C D : ℝ)
    (hV : Continuous V) (hW : Continuous W) (hC : ∀ x, |V x| ≤ C)
    (hD : ∀ x, |W x| ≤ D) :
    (schrodinger V C hV hC).domain = (schrodinger W D hW hD).domain := by
  apply SetLike.ext'
  rw [schrodinger_domain_eq,schrodinger_domain_eq]

theorem schrodinger_action_of_derivatives (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V)
    (hC : ∀ x, |V x| ≤ C) (u : (schrodinger V C hV hC).domain)
    (df ddf : H) (hfd : ((u:H),df) ∈ closedGraph) (hdd : WeakDerivative df ddf) :
    schrodinger V C hV hC u = -ddf + multiplier V C hV hC (u:H) := by
  obtain ⟨hu,he⟩ := schrodinger_member_of_two_derivatives V C hV hC
    u.val df ddf hfd hdd
  exact he

theorem schrodinger_action_difference (V W : ℝ → ℝ) (C D : ℝ)
    (hV : Continuous V) (hW : Continuous W) (hC : ∀ x, |V x| ≤ C)
    (hD : ∀ x, |W x| ≤ D)
    (a : (schrodinger V C hV hC).domain) (b : (schrodinger W D hW hD).domain)
    (hab : (a:H) = (b:H)) :
    schrodinger V C hV hC a-schrodinger W D hW hD b =
      multiplier V C hV hC (a:H)-multiplier W D hW hD (a:H) := by
  obtain ⟨df,ddf,hfd,hdd⟩ :=
    (schrodinger_domain_iff_two_derivatives V C hV hC _).mp a.property
  have hfd' : ((b:H),df) ∈ closedGraph := hab ▸ hfd
  rw [schrodinger_action_of_derivatives V C hV hC a df ddf hfd hdd,
    schrodinger_action_of_derivatives W D hW hD b df ddf hfd' hdd,← hab]
  abel

end M15.ClosedForm

namespace M15.Jost522.Fredholm.Eulerian
open M15.ClosedForm

theorem boundedPotential_decomp (c x : ℝ) :
    boundedPotential c x = (1-4*c)*(v x-kappa x)+(1-2*c)*kappa x := by
  unfold boundedPotential W radialW
  ring

theorem eulerian_signed_potential (sigma g x : ℝ) :
    boundedPotential (sigma*g) x =
      (1-4*sigma*g)*(v x-kappa x)+(1-2*sigma*g)*kappa x := by
  rw [boundedPotential_decomp]
  ring

theorem eulerian_operator_common_domain (c t : ℝ) :
    (eulerianSchrodinger c).domain = (eulerianSchrodinger t).domain :=
  schrodinger_common_domain _ _ _ _ _ _ _ _

theorem eulerian_operator_domain_weak (c : ℝ) :
    ((eulerianSchrodinger c).domain : Set H) = secondDerivativeDomain :=
  schrodinger_domain_eq _ _ _ _

theorem eulerian_operator_weak_action (c : ℝ) (u : (eulerianSchrodinger c).domain)
    (df ddf : H) (hfd : ((u:H),df) ∈ closedGraph) (hdd : WeakDerivative df ddf) :
    eulerianSchrodinger c u = -ddf+potentialCLM c (u:H) :=
  schrodinger_action_of_derivatives _ _ _ _ u df ddf hfd hdd

theorem eulerian_operator_action_difference (c t : ℝ)
    (a : (eulerianSchrodinger c).domain) (b : (eulerianSchrodinger t).domain)
    (hab : (a:H) = (b:H)) :
    eulerianSchrodinger c a-eulerianSchrodinger t b =
      potentialCLM c (a:H)-potentialCLM t (a:H) :=
  schrodinger_action_difference _ _ _ _ _ _ _ _ a b hab

theorem eulerian_operator_compact_C2 (c : ℝ) (a b : CoreTest) (hab : a.df = b.f) :
    ∃ h : a.pair.1 ∈ (eulerianSchrodinger c).domain,
      eulerianSchrodinger c ⟨a.pair.1,h⟩ = -b.pair.2+potentialCLM c a.pair.1 :=
  schrodinger_compact_C2 _ _ _ _ a b hab

theorem eulerian_operator_minus_nonnegative (g : ℝ) (hg : 0 ≤ g) :
    ∀ z : (eulerianSchrodinger (-g)).domain, 0 ≤ ⟪eulerianSchrodinger (-g) z,(z:H)⟫_ℝ := by
  exact (eulerianSchrodinger_exact_threshold (-g)).mpr (by linarith [staticCritical_pos])

end M15.Jost522.Fredholm.Eulerian
