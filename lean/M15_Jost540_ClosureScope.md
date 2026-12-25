# M15 v540 Rimandi: concrete analytic Fredholm–Volterra–Jost–Pais closure

Equation (1301), p. 278, canonical M15_540_Rimandi(1).zip (see version and
SHA-256 ledger). Unit frequency and the actual Eulerian potentials v, W,
with the positive finite measure (v+W) dx and genuine nuclear Green operator.

The determinant is characterized by the standard norm-small trace-log germ
for nuclear operators. For every fixed complex coupling, its unique entire
continuation along scalar multiples of the concrete kernel is the full
absolutely convergent Fredholm minor series; at scalar 1 this is the
ordinary Fredholm determinant of the given operator pencil. The entire
dependence in the coupling is separately verified. The determinant
coincides on the actual norm-small similarity neighborhood with the
previous concreteDet and is its unique entire continuation, rather than
using the raw trace-log outside its domain of convergence.

The solution of the actual Volterra equation is twice differentiable and
solves the Schrödinger equation at unit frequency. Reflection gives the
left Jost solution (even Eulerian potential). Their Wronskian is constant
and equals 2i times the incoming amplitude; so the determinant equals
f(0)f'(0)/i. For real couplings the conserved current gives
|A|²−|B|²=1, and hence A≠0. Normalizing the incident coefficient to one gives
transmission amplitude 1/A and transmitted flux 1/|D|². These are analytical
results in Lean, with no numeric sampling or external analytic hypotheses.

Scope: the concrete real-frequency identity, not a general spectral
determinant API for arbitrary trace-class operators, nor certification of
every equation in M15. The manuscript itself is unchanged.
