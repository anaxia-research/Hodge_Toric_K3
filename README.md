# Hodge–Toric K3

Lean 4 formalization (Mathlib) and exact computations for
**Cyclic-Iterated Calabi–Yau Manifolds from K3 Involutions**
by Deep Bhattacharjee, Pallab Nandi and Sanjeevan Singha Roy.

## Lean (`HodgeToricK3/`)

| File | Content |
|------|---------|
| `Lattice.lean` | The K3 lattice `U³ ⊕ E₈(-1)²`: rank 22, symmetric, even, determinant `-1`; `E₈` positive definite (explicit `LDLᵀ` sum of squares); the hyperbolic plane has signature `(1,1)`. |
| `Nikulin.lean` | Nikulin's existence conditions for 2-elementary lattices; exactly **75** triples `(r,a,δ)` of non-symplectic involutions on K3 surfaces (**64** pairs `(r,a)`); Borcea–Voisin mirror symmetry `(r,a) ↦ (20-r,a)`. |
| `Towers.lean` | The Hodge algebra of K3 towers (iterated Borcea–Voisin / Cynk–Hulek construction): the product is commutative, associative and unital; `Pp ± sQ` is multiplicative when `s² = uv`; closed formula for the Hodge polynomial of any tower; Euler numbers, including Cynk–Hulek's `(6ⁿ + 3(-2)ⁿ)/2` for every `n` and Borcea–Voisin's `12(r-10)`. |
| `Dim20.lean` | Kernel-checked Hodge numbers of Calabi–Yau 20- and 21-folds built from K3 surfaces and elliptic curves (`h^{p,0}`, `h^{1,1}`, `h^{n-1,1}`, Euler numbers), the rigid 20-fold `S(20,2)^{10}`, and the failure of the factorwise mirror for three factors. |
| `Ladder.lean` | The Fermat ladder `X_n ⊂ ℙ^{n+1}`: integrality of the Euler formula for every `n`, values for `n = 2,3,4,5,20`, the moduli count `C(2n+3,n+1) - (n+2)²`; corrected values (sextic `χ = 2610` so `χ/24 ∉ ℤ`, the Calabi–Yau fourfold Hodge relation, `ℙ⁷[2,2,2,2]` is a threefold with `χ = -128`); toric intersection numbers on `ℙ(1,1,1,3)`; Yau–Zaslow numbers; Fujiki constants. |
| `Cyclic.lean` | Cyclic iteration of towers: the Kummer relation `h(S(18,4)) = h(E)²` in every commutative ring with `s² = uv`; the Betti values `(εA, εB, εC)` of the 63 base pairs, with `|εB| < εA`, `0 < εC < εA`, `15 ≤ εA ≤ 44` (extremes only at `(11,11)` and `(18,0)`) and `b = 24` for every K3 surface; the growth bound `2b < 4∏εA` for towers of any length; the total Betti numbers of elliptic towers, their recurrence and the two-step law `b(E^{2k}) = 6 b(E^{2k-1})`. |

`Axioms.lean` prints the axioms of every theorem; all of them use only
`propext`, `Classical.choice` and `Quot.sound`.

Build with `lake exe cache get && lake build`, then `lake env lean Axioms.lean`.

## Python (`code/`)

* `nikulin.py` – enumeration of the 75 Nikulin triples.
* `towers.py` – Hodge polynomials of K3 towers and of the Fermat ladder; checks against
  Borcea–Voisin, Cynk–Hulek and the Vafa–Witten orbifold.
* `cyclic.py` – cyclic iteration: factorisation of the Hodge vectors of the 64 base pairs in `ℤ[x,y]` (rank 63, single relation `h(S(18,4)) = h(E)²`), Betti formula and growth bound on random towers, elliptic towers, Gaussian Hodge diagonal (needs SymPy).
* `dim20.py` – tables in dimensions 20–24 and the number of distinct Hodge pairs
  `(h^{1,1}, h^{n-1,1})` (184,926 in dimension 20).

Run `python3 code/dim20.py` from the `code/` folder (exact integer arithmetic, no dependencies).

## Fermat quartic (`fermat/`)

Exact computations (Python 3, SymPy) for the involutions of the Fermat quartic
(Section 8 and Appendix C of the paper). Outputs are in `fermat/logs/`.

| script | what it checks |
|---|---|
| `fermat/code/involutions.py` | the 1536 projective automorphisms, the 103 involutions, the six conjugacy classes, eigenspaces, fixed loci and the symplectic test |
| `fermat/code/common.py` | the 48 lines and their intersection matrix |
| `fermat/code/discriminant_subgroup.py` | a Z-basis of NS (determinant −64), the action of each symplectic class on NS, and the subgroup H of the discriminant group |
| `fermat/code/quotient_curves.py` | the lattice spanned by curves on each quotient (discriminants −16, −64, −256·16²) |
| `fermat/code/fibrations.py` | j-invariants and invariants of the elliptic fibrations on the quotients |
| `fermat/code/horikawa_smooth.py` | smoothness of the branch curve in Horikawa's example |

Run, for example, `python3 fermat/code/involutions.py`.
