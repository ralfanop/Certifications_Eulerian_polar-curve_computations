# M15 v540: positive real wave-number Fredholm–Volterra–Jost–Pais theorem

Canonical source: `M15_540_Rimandi(1).zip`, 540 pages, equation (1301)
and equation (1300), page 278. The generalization is mathematical, not an
editorial alteration of the manuscript. The manuscript's outgoing frequency
is set to 1 at this location; the zero-energy determinant is explicitly
different.

## Scope and proof

Let q>0 and use the *actual* Eulerian v and W from the previous certified
geometry. The coordinate s=qx gives v_q(s)=v(s/q)/q²,
W_q(s)=W(s/q)/q². The derived even nonnegative continuous profile has finite
mass and finite first moment, with no small-mass condition. Its measure
pushes forward under s↦s/q to (1/q) times the original Eulerian measure ν.
The exact scaled Hilbert realization is on L² of this profile measure.
The operator acts with the actual physical Green kernel
G_q(x,y)=i exp(iq|x-y|)/(2q) and original physical potential
v(y)-σ z W(y), as verified by an a.e. integral formula after dilation.

The full determinant series is entire in complex coupling z, and its
absolutely convergent terms agree with the minors of G_q M_σ under the
original measure ν, term by term (including the product-measure
Jacobian and the determinant scaling). A scalar-ray identity identifies
the local nuclear trace-log germ of the actual operator with the entire
minor series. Thus the uniquely continued ordinary Fredholm determinant is
the minor series at t=1; the use of this characterization does not rely on
a general Mathlib trace-class determinant API.

The full Volterra integral equation in physical x, the left and right
Jost ODE at energy q², the plane-wave and derivative decompositions, and
the two-end incoming/reflected limits are derived. The Wronskian equals
2iq times the determinant at every x and complex coupling. Real couplings
satisfy |A|²-|B|²=1; A is nonzero, the unit-incident transmission
amplitude is 1/D and the transmitted flux is 1/|D|².
The q=1 specialization of D agrees with the previous concrete
determinant in Lean.

The trace-log uses the dilated Hilbert-space realization. The
physical-coordinate measure transport and exact original-coordinate
integral-minor series are proved, without asserting a separate
general equivalence API for arbitrary L² measure rescalings.
The zero threshold q=0 (requiring a different kernel) and complex wave
numbers are excluded. There is no claim about other parts of M15.

## Reproducibility

Strict compilation with Lean 4.19.0 and Mathlib v4.19.0, then the union
axiom audit of all named new theorems, using the exact previous source
closure. The previous and new SHA-256 ledgers and semantic delta are
included; `verify_m15_jost540_parametric.py` supports imports, run, and
audit_compiled modes. No new axioms or sorry.
