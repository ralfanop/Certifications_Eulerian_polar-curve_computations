# M16 v16.5 §14.2, Proposition 14.2: essential self-adjointness of `−d²/dz² + c` on the Dirichlet and Robin cores — 28 Nov 2026

Scope: Manuscript 16 only. The LaTeX source is not modified. Manuscripts 11–15 are not touched.
Toolchain: Lean `v4.35.0-rc3`, Mathlib `0272bbe1c093d038d7257ab15306abd58245f9ff`.
New file: `lean/Manuscript16/RobinDirichletEssentialSelfAdjoint20261128.lean` (65 audited declarations), SHA-256
`389184f7814340fd4b99bddd2d19e4c2c13a7f6bd5827c79ff16a0794309cf26`. It imports `Mathlib` and
`Manuscript16.RobinDirichletRealisation20261125` (#611), hence the merged Robin–Dirichlet modules of #603, #605,
#606, #607, #610, all unchanged in `main` = `b4a8319c4316f8a9e90f28871d96fd52b254adf7` (branch base, merge of #747)
and not re-proved.

## Starting point

#611 builds `H_D = t + K_D⁻¹`, `H_R = t + K_R⁻¹` on `L²((0,∞); ℂ)` and proves that they are self-adjoint and
extend `−d²/dz² + c` on the Dirichlet core `{φ ∈ C²_c(ℝ) : φ(0) = 0}` and on the Robin core
`{φ ∈ C²_c(ℝ) : φ'(0) = −β φ(0)}` (`HD_core`, `HR_core`). Its record and the register list as still open for
Proposition 14.2 "essential self-adjointness on the cores of #610". An extension of a symmetric operator by a
self-adjoint one does not determine the self-adjoint operator; only the core property does. This file proves it.
No open PR touches Manuscript 16 or 17 (checked 28 Nov 2026, 20:55 UTC through the REST API: the open PRs #753,
#752, #748, #745, #720, #679, #584, #474, #394 concern Manuscripts 11–15 or `SharedCore`; none of their files lies
under `lean/Manuscript16`, `lean/Manuscript17`, `numerics/arb/m16*`, `numerics/arb/m17*`, `audits/M16_M17*` or has
`M16`, `M17`, `Fefferman`, `Cassini` in its path).

## Statements

`c = ‖κ‖²`, `β > 0`, `t < c − β²`, `a = √(c − t)` (so `a > β`), `L2 = L²((0,∞); ℂ)`, `IsTest φ`: `φ : ℝ → ℝ` is `C²`
with compact support, `Hloc a φ = −φ'' + a² φ` (#610). `coreD`, `coreR β` are the complex spans in `L2` of the
classes of the Dirichlet, resp. Robin, test functions; `spanD a`, `spanR a β` the complex spans of the classes of
`Hloc a φ` for the same `φ`.

| Declaration | Statement |
|---|---|
| `realisation_hasCore` | **Core criterion**: `K` bounded, self-adjoint, injective, `t` real, `V` a dense submodule with `K(V) ≤ D ≤ ran K` ⇒ `D` is a core of `t + K⁻¹` (Mathlib `LinearPMap.HasCore`: the closure of `(t + K⁻¹)|_D` is `t + K⁻¹`) |
| `eq_realisation_of_hasCore` | **Maximality**: a self-adjoint `T` containing `(t + K⁻¹)|_D`, `D` a core, equals `t + K⁻¹` (`T` closed ⇒ `T ⊇ t + K⁻¹`; for `x ∈ dom T`, `d = x − K((T − t)x)` satisfies `T d = t d` and `⟪d, e⟫ = ⟪d, (T − t)K e⟫ = 0` for every `e`) |
| `domRestrict_le_of_generators` | agreement on a generating set ⇒ `f|_{span s} ≤ T` |
| `st1`, `st2`, `gfun`, `gfun_bounded` | `σ = Real.smoothTransition`; `σ'`, `σ''` vanish outside `[0, 1]`; `g_a = σ'' + 2a σ'` is bounded |
| `cutoff`, `DecaySol`, `DecaySol.isTest` | `φ_n(z) = σ(z + 2) σ(n − z) u(z)` is `C²` with support in `[−2, n]` whenever `u` is a classical solution of `−u'' + a² u = ψ` on `ℝ` |
| `DecaySol.eventuallyEq_mid`, `DecaySol.eventuallyEq_tail` | `φ_n = u` on `(−1, n − 1)`; `φ_n = A σ(n − ·) e^{−a·}` on `(R, ∞)` |
| `Hloc_tailFun`, `DecaySol.Hloc_cutoff_sub` | for `n ≥ R + 2`, `z > 0`: `−φ_n''(z) + a² φ_n(z) − ψ(z) = −A e^{−az} g_a(n − z)` |
| `DecaySol.abs_Hloc_cutoff_sub_le`, `DecaySol.norm_sub_le` | `‖(−d² + a²) φ_n − ψ‖_{L²(0,∞)} ≤ \|A\| M e^{−a(n−1)/2} ‖e^{−az/2}‖` |
| `DecaySol.tendsto`, `DecaySol.mem_closure` | `(−d² + a²) φ_n → ψ` in `L²(0,∞)` |
| `exists_tail_zero`, `I1_eq`, `I2_eq_zero`, `solD_tail`, `solR_tail`, `decaySol_D`, `decaySol_R` | for `ψ` continuous with compact support, `ψ = 0` on `[R, ∞)`: `u_D[ψ] = (I₁(R)/a) e^{−az}` and `u_R[ψ] = (I₁(R)/a + C_ψ/(a − β)) e^{−az}` on `[R, ∞)` (classical solutions of #603, defined on all of `ℝ`) |
| `mem_closure_rangeD`, `mem_closure_rangeR` | every real continuous compactly supported `ψ` is an `L²(0,∞)`-limit of `(−d² + a²) φ` with `φ` in the Dirichlet core (`φ_n(0) = u_D(0) = 0`), resp. the Robin core (`φ_n'(0) = u_R'(0) = −β u_R(0) = −β φ_n(0)`, `n ≥ 2`) |
| `dense_of_mem_closure`, `dense_spanD`, `dense_spanR` | **`spanD a`, `spanR a β` are dense in `L²(0,∞)`** (Mathlib `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, real and imaginary parts) |
| `map_spanD_le`, `map_spanR_le`, `coreD_le_domain`, `coreR_le_domain` | `K_D(spanD a) ≤ coreD ≤ dom H_D`, `K_R(spanR a β) ≤ coreR β ≤ dom H_R` (`K (Hloc a φ) = φ`, #610) |
| `HD_hasCore`, `HR_hasCore` | **`coreD` is a core of `H_D`, `coreR β` a core of `H_R`** |
| `HD_essentiallySelfAdjoint`, `HR_essentiallySelfAdjoint` | `(H_D\|coreD)‾ = H_D`, `(H_R\|coreR β)‾ = H_R`, both self-adjoint |
| `HD_unique`, `HR_unique` | **every self-adjoint `T` on `L²(0,∞)` with each Dirichlet (resp. Robin) test function in `dom T` and `T φ = −φ'' + c φ` a.e. is `H_D` (resp. `H_R`)** |
| `prop14_2_essential_selfadjoint` | manuscript form: the eight statements above at `a = √(‖κ‖² − t)` |

By #632 (`prop14_2_level_independence`, not re-proved) `H_D`, `H_R` do not depend on the level `t < c − β²`, so
`coreD` and `coreR β` are cores of the fixed pair of self-adjoint operators of Proposition 14.2, and these are the
unique self-adjoint realisations of `−d²/dz² + c` on `L²(0,∞)` containing the respective core.

## Method

The graph of `t + K⁻¹` is the range of the continuous map `v ↦ (K v, v + t K v)`; for `v ∈ V`,
`(K v, v + t K v)` lies in the graph of the restriction to `D` because `K v ∈ D`. By continuity and density of
`V`, the closure of the restricted graph contains the whole graph; the converse inclusion holds since the graph of
a self-adjoint operator is closed. For the density of `spanD a`, a compactly supported continuous `ψ` is written
as `(−d² + a²) u` with `u = u_D[ψ]` (variation of parameters of #603), which is `A e^{−az}` beyond the support
of `ψ`. The cut-off `φ_n` keeps the boundary values of `u` at `0` and differs from `u` only on `[n − 1, n]`, where
the defect is `−A e^{−az}(σ''(n − z) + 2a σ'(n − z))`, exponentially small in `L²`. The same works for `u_R[ψ]`,
whose Robin condition `u_R'(0) = −β u_R(0)` is that of #603.

## Published results cited (not re-proved)

None beyond Mathlib: the density of continuous compactly supported functions in `L²` of a regular measure, the
closedness of adjoints (`LinearPMap.adjoint_isClosed`), and the elementary closure and core API of
`LinearPMap` are Mathlib theorems at the pinned commit.

## Not claimed

Identification of `dom H_D`, `dom H_R` with `{u ∈ H²(0,∞) : u(0) = 0}`, `{u ∈ H²(0,∞) : u'(0) = −β u(0)}` (no
half-line Sobolev space or trace theorem is used); that `C^∞_c` test functions form cores (the cores here are
`C²` with compact support); the essential spectrum `[c, ∞)`; the kernel identity
`K_R(a) f = ∫ G_R(·, w) f(w) dw` for `a < β`; Schatten-ideal membership; any Maxwell or geometric
identification; correspondence with the printed Proposition 14.2 of `16.tex` (source not in the repository).

## Certification

Local run on the pinned toolchain (28 Nov 2026): the six imported modules and the new module compile with exit 0,
no warning in the new module; `#print axioms` for all 65 declarations (40 lists wrapping over several lines) and
for the 219 reports of the six imported modules (30 wrapped lists): only `propext`, `Classical.choice`,
`Quot.sound`. The certifying run is the exact-head job of
`.github/workflows/m16-robin-essential-selfadjoint-20261128.yml` on the PR head (not yet run when this record was
written).
