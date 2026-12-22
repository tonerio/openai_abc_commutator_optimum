# The optimal positivity budget for a sign-matrix commutator

Let $A$ be an $n$ by $f$ sign matrix, $n,f>0$, with rows $a_i$. Suppose that for every real vector $v$,

$$
\sum_i (a_i v)^2=n\lVert v\rVert^2,\qquad
\sum_i (a_i v)^4\le 3n\lVert v\rVert^4.
$$

Fix an integer $q\ge2$, a row set $I$, and integers $0\le d_i<q$ for $i\in I$.
Impose two bounds with the **same** constant $c$:

$$
|I^c|\le cn,\qquad \sum_{i\in I} d_i\le cnq .
$$

**The largest uniform $c$ for which the form below is strictly positive on every nonzero vector is $1/25$.**

$$
H(v)=\sum_{i\in I}(q-1-2d_i)(a_i v)^2.
$$

This is 400 times the sufficient budget $10^{-4}$ in the commutator step of the abc manuscript (lines 2211–2272).
The conclusion concerns that form, not optimality for freeness, the Koszul complex or abc.

## Why the endpoint is included

One square bounds both losses. At equality the ratio of two nonzero scores would have absolute value $\sqrt{6}$.
A rational-linear map can kill the degree-zero scores without killing a deleted score.
Applying both moments to this new vector rules out equality. Rational entries suffice for this direction.

For every larger budget, three permutation orbits of sign rows give a finite example with $q=2$ and $H(v)=0$.
For instance, at $49/1200$ use 97 columns, row sums 7, 17, 23 and multiplicities 529, 22, 49 before permutation.
The [proof note](ABC_OPTIMALITY.md) gives the construction and the limiting argument.

## Reading the formalization

[Formulas](Formulas.lean) defines the form, obstruction and uniform budget. The [statement file](Challenge.lean)
imports only Mathlib. Its 12 placeholders are isolated from [the solution](Solution.lean).
Each statement is a separate target in [the comparison](comparator.json).

| Theorems under `SignCommutator` | Content |
|---|---|
| `ABC.joint_square`, `ABC.budget` | One square prices the deleted rows and the degrees together |
| `ABC.positive`, `ABC.rational_endpoint`, `ABC.sign_commutator` | Strict positivity below $1/25$, and at $1/25$ for rational and sign rows |
| `ABC.scalar_endpoint` | A rational example: the two scalar moments alone do not exclude equality |
| `ABC.Sharp.moments`, `ABC.Sharp.three_orbits`, `ABC.Sharp.concrete` | Permutation orbits of sign rows and the example at $49/1200$ |
| `ABC.Sharp.above`, `ABC.Sharp.threshold`, `ABC.Sharp.optimal` | An obstruction exists exactly above $1/25$, the greatest uniform budget |

The proofs are in [CommutatorAndRank](CommutatorAndRank.lean) and [SharpBudget](SharpBudget.lean).

## Companion modules

The solution also builds the following modules, and the axiom audit covers all of them.
They are separate local estimates, not targets of the comparison.

| Namespace under `SignCommutator` | Module | Results | Source |
|---|---|---|---|
| `Moment` | [SimplexMoment](SimplexMoment.lean) | Normalized continuous fourth-root bound $611/625=0.9776$ (strict); scalar grid step $1.219$ | [abc](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/build/main.tex), lines 1087–1123 |
| `ERH` | [CommutatorAndRank](CommutatorAndRank.lean) | Least quartic error constant $1/15$ for a radial kernel | [ERH](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex), lines 4044ff. |
| `Vandermonde` | [VandermondeValuation](VandermondeValuation.lean) | Minimum determinant valuation on distinct integer nodes | [ERH](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex), lines 546–566 |
| `Tate` | [CommutatorAndRank](CommutatorAndRank.lean) | Tensor rank, common subspaces, amplification, ordered products and inverse perturbations | [Tate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex), lines 739–755, 980–1051 and 1132–1169 |
| `Sym` | [CommutatorAndRank](CommutatorAndRank.lean) | Good-prime trace bound $p\lvert b_m(p)\rvert^2+3m\le p(m+1)^2$ under the unit-root and integer trace hypotheses | [Symmetric powers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex), lines 47301–47311 |
| `Staircase` | [Staircase](Staircase.lean) | Subadditivity from submodularity, integer rescaling and lower semicontinuity along relative squeezes; polygonal costs | [Symmetric powers](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex), lines 45611ff. and 47070–47082 |
| `Staircase.maximum` | [Staircase](Staircase.lean) | Finite maximum bound, sharpened using minima | [Tate–Shafarevich groups](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex), lines 4776–4780 |

These are local estimates, not proofs of the global conjectures. See [source locations and scope](formalization.yaml).

## Verification

Use Lean 4.36.0 with the Mathlib revision in the manifest. From the repository root:

```sh
lake --wfail build
lake env lean -j1 -DwarningAsError=true scripts/Audit.lean
lake comparator
```

The audit checks every local proof declaration, including private lemmas, and permits only
`propext`, `Classical.choice` and `Quot.sound`. The comparison checks the 12 statements and their definitions.
The manual preflight workflow uses the pinned registry revision; its invocation is separate from a local build.
