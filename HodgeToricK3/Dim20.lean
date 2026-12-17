import Mathlib

/-!
# Hodge numbers of Calabi–Yau manifolds of dimension 20 built from K3 surfaces

Exact computation of Hodge polynomials of K3 towers with dense integer polynomials in
`u, v` (a list of rows, row `i` holding the coefficients of `u^i v^j`).  The recursion is the
one of `HodgeToricK3.combine`: `Pp ← Pp₁ Pp₂ + uv Q₁ Q₂`, `Pm ← Pm₁ Pm₂`,
`Q ← Q₁ Pp₂ + Pp₁ Q₂`, and the Hodge polynomial is `Pp + Pm`.
All statements are checked by the kernel.
-/

namespace HodgeToricK3.Dense

/-- Dense bivariate integer polynomials. -/
abbrev Poly := List (List ℤ)

def addRow : List ℤ → List ℤ → List ℤ
  | [], r => r
  | r, [] => r
  | a :: r, b :: s => (a + b) :: addRow r s

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => addRow a b :: add p q

def mulRow : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: r, s => addRow (s.map (a * ·)) (0 :: mulRow r s)

def mulRowPoly (r : List ℤ) (q : Poly) : Poly := q.map (mulRow r)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (mulRowPoly a q) ([] :: mul p q)

def coeff (p : Poly) (i j : ℕ) : ℤ := (p.getD i []).getD j 0

/-- `u v`. -/
def uv : Poly := [[], [0, 1]]

structure D where
  Pp : Poly
  Pm : Poly
  Q : Poly

def combine (X Y : D) : D :=
  ⟨add (mul X.Pp Y.Pp) (mul uv (mul X.Q Y.Q)), mul X.Pm Y.Pm,
    add (mul X.Q Y.Pp) (mul X.Pp Y.Q)⟩

def towerOf : List D → D
  | [] => ⟨[[1]], [[1]], []⟩
  | [X] => X
  | X :: L => combine X (towerOf L)

def hodge (X : D) : Poly := add X.Pp X.Pm

/-- Elliptic curve with `-1`. -/
def ell : D := ⟨[[1], [0, 1]], [[0, 1], [1]], [[4]]⟩

/-- K3 surface with a non-symplectic involution of type `(r, a)`, fixed curve of genus
`g = (22-r-a)/2` and `k = (r-a)/2` rational curves (generic case). -/
def k3 (r a : ℕ) : D :=
  let g : ℤ := ((22 - r - a) / 2 : ℕ)
  let k : ℤ := ((r - a) / 2 : ℕ)
  ⟨[[1], [0, (r : ℤ)], [0, 0, 1]], [[0, 0, 1], [0, 20 - (r : ℤ)], [1]],
    [[k + 1, g], [g, k + 1]]⟩

/-- Euler number from the Hodge polynomial. -/
def euler (p : Poly) : ℤ :=
  ((List.range p.length).map fun i =>
    ((List.range (p.getD i []).length).map fun j => (-1) ^ (i + j) * coeff p i j).sum).sum

/-! ### Checks against the literature -/

/-- Borcea–Voisin threefold from `(r, a) = (1, 1)`: `h¹¹ = 6`, `h²¹ = 60`. -/
theorem bv_1_1 : coeff (hodge (towerOf [k3 1 1, ell])) 1 1 = 6 ∧
    coeff (hodge (towerOf [k3 1 1, ell])) 2 1 = 60 := by decide +kernel

/-- Three elliptic curves (Vafa–Witten orbifold): `h¹¹ = 51`, `h²¹ = 3`. -/
theorem ell_cube : coeff (hodge (towerOf [ell, ell, ell])) 1 1 = 51 ∧
    coeff (hodge (towerOf [ell, ell, ell])) 2 1 = 3 := by decide +kernel

/-- Two elliptic curves give the Kummer surface: `h¹¹ = 20`, `h²⁰ = 1`. -/
theorem ell_square : coeff (hodge (towerOf [ell, ell])) 1 1 = 20 ∧
    coeff (hodge (towerOf [ell, ell])) 2 0 = 1 := by decide +kernel

/-! ### Dimension 20 -/

/-- Ten copies of the K3 surface of type `(20, 2)`: a rigid Calabi–Yau `20`-fold with
`h^{1,1} = 4700`, `h^{19,1} = 0` and `h^{p,0} = 0` for `0 < p < 20`. -/
theorem k3_20_2_pow10 :
    coeff (hodge (towerOf (List.replicate 10 (k3 20 2)))) 1 1 = 4700 ∧
    coeff (hodge (towerOf (List.replicate 10 (k3 20 2)))) 19 1 = 0 ∧
    coeff (hodge (towerOf (List.replicate 10 (k3 20 2)))) 20 0 = 1 ∧
    (∀ p ∈ List.range 19, coeff (hodge (towerOf (List.replicate 10 (k3 20 2)))) (p + 1) 0 = 0) := by
  decide +kernel

/-- Twenty elliptic curves: `h^{1,1} = 3060`, `h^{19,1} = 20`, Euler number
`1828079221604352 = (6^20 + 3·2^20)/2`. -/
theorem ell_pow20 :
    coeff (hodge (towerOf (List.replicate 20 ell))) 1 1 = 3060 ∧
    coeff (hodge (towerOf (List.replicate 20 ell))) 19 1 = 20 ∧
    euler (hodge (towerOf (List.replicate 20 ell))) = 1828079221604352 := by
  decide +kernel

/-- Ten copies of the K3 surface of type `(1, 1)` (double plane branched over a sextic):
`h^{1,1} = 55`, `h^{19,1} = 190`. -/
theorem k3_1_1_pow10 :
    coeff (hodge (towerOf (List.replicate 10 (k3 1 1)))) 1 1 = 55 ∧
    coeff (hodge (towerOf (List.replicate 10 (k3 1 1)))) 19 1 = 190 ∧
    euler (hodge (towerOf (List.replicate 10 (k3 1 1)))) = 25308146662614 := by
  decide +kernel

/-- Dimension 21: an elliptic curve and ten K3 surfaces of type `(20, 2)`. -/
theorem dim21_example :
    coeff (hodge (towerOf (ell :: List.replicate 10 (k3 20 2)))) 1 1 = 5101 ∧
    coeff (hodge (towerOf (ell :: List.replicate 10 (k3 20 2)))) 20 1 = 1 ∧
    coeff (hodge (towerOf (ell :: List.replicate 10 (k3 20 2)))) 21 0 = 1 := by
  decide +kernel

/-! ### The factorwise Borcea–Voisin mirror is not a mirror for three factors -/

/-- `X = S(1,1)³` and `Y = S(19,1)³` (each K3 replaced by its Borcea–Voisin mirror type).
For a mirror pair of sixfolds one would need `h^{1,1}(X) = h^{5,1}(Y)` and equal Euler
numbers; instead `h^{1,1}(X) - h^{5,1}(Y) = 3 = e₂(1,1,1)` and the Euler numbers differ. -/
theorem mirror_defect :
    coeff (hodge (towerOf (List.replicate 3 (k3 1 1)))) 1 1 = 6 ∧
    coeff (hodge (towerOf (List.replicate 3 (k3 19 1)))) 5 1 = 3 ∧
    coeff (hodge (towerOf (List.replicate 3 (k3 1 1)))) 5 1 = 57 ∧
    coeff (hodge (towerOf (List.replicate 3 (k3 19 1)))) 1 1 = 357 ∧
    euler (hodge (towerOf (List.replicate 3 (k3 1 1)))) = 12204 ∧
    euler (hodge (towerOf (List.replicate 3 (k3 19 1)))) = 29700 := by
  decide +kernel

end HodgeToricK3.Dense
