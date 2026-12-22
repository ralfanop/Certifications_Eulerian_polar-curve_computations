# Eulerian Wormholes · Proposition 6R.7

This independent Lean 4.19.0 project concerns equations (297) and (298) in the 480-page edition of Manuscript 15. It uses Mathlib v4.19.0. All declarations are in the namespace `EulerianBilateral`.

## What is proved

Theorems `eq297` and `eq298` each require only α > 0. Each equates a spectral endpoint with an energy integral, a bilateral Fourier sum and a cubic double sum in the printed order. The lower single sum and the upper double sum carry the parity character.

* `parameter_exists` proves existence and uniqueness of the MRS amplitude in the open interval (0, 1/2).
* `reduction254` reduces the angular symbol by two integrations by parts. The proof uses a bounded angular speed and a continuous first derivative. It does not require an exponential Fourier bound.
* `operator254`, `spectrum254` and `entry254` identify the bounded operator on bilateral square-summable sequences, its complex spectrum and its real column at index zero. The endpoints are defined by infimum and supremum.
* `cubic_value` reindexes Mathlib's classical Dirichlet L-value. `absolute_pairs` proves absolute convergence on the product of two integer lattices. Both energy integrands are interval integrable.

## Scope

The starting representations are the rotated symbol (254) in first-quadrant coordinates and the scalar identities (295) and (296). The earlier derivation from the Jacobi operator derivative in (228)–(231), and the derivation of the energy functions from probability laws, are separate mathematical results. The proof here concerns the infinite frozen operator. It makes no claim about finite sections.

## Reproduction

Run the following from this directory with the pinned toolchain available.

    lake update
    lake exe cache get
    lake build M15Bilateral
    lake env lean Audit.lean

The last command prints axiom dependencies and the main theorem types. The expected axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`.
