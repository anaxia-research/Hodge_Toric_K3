import Mathlib

/-!
# K3 towers: the Hodge algebra of the iterated Borcea–Voisin construction

A Calabi–Yau manifold `X` with an involution `ι` acting by `-1` on the holomorphic volume
form and fixing a smooth divisor `D` is recorded by three Hodge polynomials in a commutative
ring `R` (in practice `ℤ[u, v]`):

* `Pp` – the `ι`-invariant part of `H*(X)`,
* `Pm` – the anti-invariant part,
* `Q`  – the Hodge polynomial of `D`.

The product of two such pairs (blow up the fixed locus of `ι₁ × ι₂` on `X₁ × X₂` and divide
by the involution) has data `combine uv X Y` below, where `uv` is the class of `u v`.
We prove that this product is commutative and associative with unit, and that
`Pp + s Q` is multiplicative whenever `s² = uv`.  This gives the closed formula
`2 Pp(X₁ ⋯ X_m) = ∏ (Pp_i + s Q_i) + ∏ (Pp_i - s Q_i)`, `Pm(X₁ ⋯ X_m) = ∏ Pm_i`.
Specialising at `u = v = -1` gives Euler numbers, recovering the formulas of Cynk–Hulek and
Borcea–Voisin.
-/

namespace HodgeToricK3

variable {R : Type*} [CommRing R]

/-- Hodge data of a Calabi–Yau manifold with an involution. -/
@[ext] structure HData (R : Type*) where
  Pp : R
  Pm : R
  Q : R

/-- The product of two Calabi–Yau manifolds with involution. -/
def combine (uv : R) (X Y : HData R) : HData R :=
  ⟨X.Pp * Y.Pp + uv * (X.Q * Y.Q), X.Pm * Y.Pm, X.Q * Y.Pp + X.Pp * Y.Q⟩

/-- The unit for `combine` (a point with the trivial involution and empty divisor). -/
def unitData : HData R := ⟨1, 1, 0⟩

theorem combine_comm (uv : R) (X Y : HData R) : combine uv X Y = combine uv Y X := by
  ext <;> simp [combine] <;> ring

theorem combine_assoc (uv : R) (X Y Z : HData R) :
    combine uv (combine uv X Y) Z = combine uv X (combine uv Y Z) := by
  ext <;> simp [combine] <;> ring

theorem combine_unit (uv : R) (X : HData R) : combine uv unitData X = X := by
  ext <;> simp [combine, unitData]

/-- `Pp + s Q` is multiplicative when `s² = uv`. -/
theorem combine_plus (uv s : R) (hs : s ^ 2 = uv) (X Y : HData R) :
    (combine uv X Y).Pp + s * (combine uv X Y).Q = (X.Pp + s * X.Q) * (Y.Pp + s * Y.Q) := by
  simp only [combine]
  linear_combination (-(X.Q * Y.Q)) * hs

/-- `Pp - s Q` is multiplicative when `s² = uv`. -/
theorem combine_minus (uv s : R) (hs : s ^ 2 = uv) (X Y : HData R) :
    (combine uv X Y).Pp - s * (combine uv X Y).Q = (X.Pp - s * X.Q) * (Y.Pp - s * Y.Q) := by
  simp only [combine]
  linear_combination (-(X.Q * Y.Q)) * hs

/-- The tower `X₁ ⊗ ⋯ ⊗ X_m`. -/
def tower (uv : R) : List (HData R) → HData R
  | [] => unitData
  | X :: L => combine uv X (tower uv L)

theorem tower_plus (uv s : R) (hs : s ^ 2 = uv) (L : List (HData R)) :
    (tower uv L).Pp + s * (tower uv L).Q = (L.map fun X => X.Pp + s * X.Q).prod := by
  induction L with
  | nil => simp [tower, unitData]
  | cons X L ih => simp [tower, combine_plus uv s hs, ih]

theorem tower_minus (uv s : R) (hs : s ^ 2 = uv) (L : List (HData R)) :
    (tower uv L).Pp - s * (tower uv L).Q = (L.map fun X => X.Pp - s * X.Q).prod := by
  induction L with
  | nil => simp [tower, unitData]
  | cons X L ih => simp [tower, combine_minus uv s hs, ih]

theorem tower_Pm (uv : R) (L : List (HData R)) :
    (tower uv L).Pm = (L.map fun X => X.Pm).prod := by
  induction L with
  | nil => simp [tower, unitData]
  | cons X L ih => simp [tower, combine, ih]

/-- **Closed formula** for the invariant part of a tower. -/
theorem tower_closed_formula (uv s : R) (hs : s ^ 2 = uv) (L : List (HData R)) :
    2 * (tower uv L).Pp =
      (L.map fun X => X.Pp + s * X.Q).prod + (L.map fun X => X.Pp - s * X.Q).prod := by
  rw [← tower_plus uv s hs, ← tower_minus uv s hs]; ring

/-- **Closed formula** for the Hodge polynomial `H = Pp + Pm` of a tower. -/
theorem tower_hodge (uv s : R) (hs : s ^ 2 = uv) (L : List (HData R)) :
    2 * ((tower uv L).Pp + (tower uv L).Pm) =
      (L.map fun X => X.Pp + s * X.Q).prod + (L.map fun X => X.Pp - s * X.Q).prod
        + 2 * (L.map fun X => X.Pm).prod := by
  rw [mul_add, tower_closed_formula uv s hs, tower_Pm]

/-! ### Euler numbers (`u = v = -1`, so `uv = 1` and `s = 1`) -/

/-- Euler data of an elliptic curve with `-1`: `e(H⁺) = 2`, `e(H⁻) = -2`, four fixed points. -/
def ellEuler : HData ℤ := ⟨2, -2, 4⟩

/-- Euler data of a K3 surface with a non-symplectic involution whose fixed locus is a curve
of genus `g` and `k` rational curves: `r = 11 + k - g`. -/
def k3Euler (k g : ℤ) : HData ℤ := ⟨(11 + k - g) + 2, 22 - (11 + k - g), 2 * (k + 1) - 2 * g⟩

theorem euler_tower (L : List (HData ℤ)) :
    2 * ((tower 1 L).Pp + (tower 1 L).Pm) =
      (L.map fun X => X.Pp + X.Q).prod + (L.map fun X => X.Pp - X.Q).prod
        + 2 * (L.map fun X => X.Pm).prod := by
  simpa using tower_hodge (1 : ℤ) 1 (by norm_num) L

/-- Cynk–Hulek: the tower of `n` elliptic curves has Euler number `(6ⁿ + 3(-2)ⁿ)/2`. -/
theorem euler_elliptic_power (n : ℕ) :
    2 * ((tower 1 (List.replicate n ellEuler)).Pp + (tower 1 (List.replicate n ellEuler)).Pm)
      = 6 ^ n + 3 * (-2) ^ n := by
  rw [euler_tower]
  simp [List.map_replicate, List.prod_replicate, ellEuler]
  ring

/-- Borcea–Voisin: the threefold from a K3 surface of type `(r, a)` and an elliptic curve has
Euler number `12 (r - 10)`, where `r = 11 + k - g`. -/
theorem euler_borcea_voisin (k g : ℤ) :
    (tower 1 [k3Euler k g, ellEuler]).Pp + (tower 1 [k3Euler k g, ellEuler]).Pm
      = 12 * ((11 + k - g) - 10) := by
  simp [tower, combine, unitData, k3Euler, ellEuler]
  ring

/-- Euler number of the Calabi–Yau `2m`-fold built from `m` copies of one K3 surface with
involution (tower of K3 surfaces). -/
theorem euler_k3_power (k g : ℤ) (m : ℕ) :
    2 * ((tower 1 (List.replicate m (k3Euler k g))).Pp
        + (tower 1 (List.replicate m (k3Euler k g))).Pm)
      = (15 + 3 * k - 3 * g) ^ m + (11 - k + g) ^ m + 2 * (11 - k + g) ^ m := by
  rw [euler_tower]
  simp [List.map_replicate, List.prod_replicate, k3Euler]
  ring_nf

end HodgeToricK3
