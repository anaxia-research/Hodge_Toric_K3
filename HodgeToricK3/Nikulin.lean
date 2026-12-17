import Mathlib

/-!
# Nikulin's classification of non-symplectic involutions of K3 surfaces

A non-symplectic involution of a K3 surface is determined, up to deformation, by the
invariants `(r, a, δ)` of its invariant lattice `S`: `S` is an even `2`-elementary lattice of
rank `r`, signature `(1, r-1)`, discriminant group `(ℤ/2)^a` and parity `δ`, and its
orthogonal complement in the K3 lattice is `2`-elementary of signature `(2, 20-r)` with the
same `a` and `δ`.  Nikulin's existence conditions for an even `2`-elementary lattice are
encoded in `exists2el`; the count of admissible triples is `75`, with `64` distinct pairs
`(r, a)`.
-/

namespace HodgeToricK3

/-- Nikulin's conditions for an even `2`-elementary lattice of rank `r`, length `a`,
parity `δ` and signature difference `sig = t₊ - t₋`. -/
def exists2el (r a δ : ℕ) (sig : ℤ) : Bool :=
  let s := sig % 8
  decide (a ≤ r) && decide ((r + a) % 2 = 0) &&
  (δ != 0 || decide (sig % 4 = 0)) &&
  (a != 0 || (δ == 0 && s == 0)) &&
  (a != 1 || (s == 1 || s == 7)) &&
  (a != 2 || s != 4 || δ == 0) &&
  (δ != 0 || a != r || s == 0)

/-- The admissible triple test: both the invariant lattice `(1, r-1)` and its complement
`(2, 20-r)` must exist, and `a ≤ 22 - r`. -/
def admissible (r a δ : ℕ) : Bool :=
  decide (1 ≤ r) && decide (r ≤ 20) && decide (a + r ≤ 22) &&
  exists2el r a δ (2 - (r : ℤ)) && exists2el (22 - r) a δ ((r : ℤ) - 18)

/-- All admissible Nikulin triples `(r, a, δ)`. -/
def nikulinTriples : List (ℕ × ℕ × ℕ) :=
  (List.range 21).flatMap fun r =>
    (List.range 23).flatMap fun a =>
      ([0, 1] : List ℕ).filterMap fun δ =>
        if admissible r a δ then some (r, a, δ) else none

/-- There are exactly `75` Nikulin triples. -/
theorem nikulinTriples_length : nikulinTriples.length = 75 := by decide +kernel

/-- They give `64` distinct pairs `(r, a)`. -/
theorem nikulinPairs_card :
    (nikulinTriples.map fun t => (t.1, t.2.1)).dedup.length = 64 := by decide +kernel

/-- Fixed-locus data: the fixed curve has genus `g = (22 - r - a)/2` and there are
`k = (r - a)/2` further smooth rational curves (outside the two exceptional pairs). -/
def genus (r a : ℕ) : ℕ := (22 - r - a) / 2
def rationalCurves (r a : ℕ) : ℕ := (r - a) / 2

/-- Borcea–Voisin Hodge numbers of the threefold built from `(r, a)`. -/
def bvH11 (r a : ℕ) : ℤ := 5 + 3 * r - 2 * a
def bvH21 (r a : ℕ) : ℤ := 65 - 3 * r - 2 * a

/-- Borcea–Voisin mirror symmetry: `(r, a) ↦ (20 - r, a)` swaps the two Hodge numbers. -/
theorem bv_mirror (r a : ℕ) (hr : r ≤ 20) :
    bvH11 (20 - r) a = bvH21 r a ∧ bvH21 (20 - r) a = bvH11 r a := by
  unfold bvH11 bvH21
  constructor <;> push_cast [Nat.cast_sub hr] <;> ring

end HodgeToricK3
