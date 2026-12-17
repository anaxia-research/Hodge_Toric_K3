import Mathlib

/-!
# The Fermat ladder `X_n ⊂ ℙ^{n+1}` and corrected values

`X_n` is a smooth hypersurface of degree `d = n + 2` in `ℙ^{n+1}`, a Calabi–Yau `n`-fold.
* Euler number: `χ(X_n) = ((1 - d)^{n+2} - 1)/d + n + 2`.
* Moduli count: `h^{n-1,1}(X_n) = C(2n+3, n+1) - (n+2)²` (degree-`(n+2)` monomials in
  `n+2` variables minus `dim GL(n+2)`), for `n ≥ 3`.
We prove the divisibility that makes the Euler formula integral for every `n`, and record
the values that correct the published tables.
-/

namespace HodgeToricK3

/-- Euler number of the degree-`(n+2)` hypersurface in `ℙ^{n+1}`. -/
def fermatEuler (n : ℕ) : ℤ :=
  ((1 - ((n : ℤ) + 2)) ^ (n + 2) - 1) / ((n : ℤ) + 2) + ((n : ℤ) + 2)

/-- The numerator is divisible by `d = n + 2` for every `n`. -/
theorem fermatEuler_dvd (n : ℕ) : ((n : ℤ) + 2) ∣ (1 - ((n : ℤ) + 2)) ^ (n + 2) - 1 := by
  have h := sub_dvd_pow_sub_pow (1 - ((n : ℤ) + 2)) 1 (n + 2)
  simp only [one_pow] at h
  have : (1 - ((n : ℤ) + 2)) - 1 = -((n : ℤ) + 2) := by ring
  rw [this, neg_dvd] at h
  exact h

/-- Moduli count `h^{n-1,1}(X_n)`. -/
def fermatModuli (n : ℕ) : ℕ := Nat.choose (2 * n + 3) (n + 1) - (n + 2) ^ 2

theorem quintic : fermatEuler 3 = -200 ∧ fermatModuli 3 = 101 := by decide
theorem sextic : fermatEuler 4 = 2610 ∧ fermatModuli 4 = 426 := by decide
theorem septic : fermatEuler 5 = -39984 ∧ fermatModuli 5 = 1667 := by decide
theorem k3_quartic : fermatEuler 2 = 24 ∧ fermatModuli 2 = 19 := by decide

/-- The Calabi–Yau `20`-fold of degree `22` in `ℙ^{21}`. -/
theorem fermat20 :
    fermatEuler 20 = 5577014881186619679500164242 ∧ fermatModuli 20 = 1052049481376 := by
  decide +kernel

/-- The formula `C(2n+2, n+1) - (n+2)²` printed in the published article gives `45` for the
quintic, not `101`; the correct count uses `C(2n+3, n+1)`. -/
theorem published_formula_wrong :
    Nat.choose (2 * 3 + 2) (3 + 1) - (3 + 2) ^ 2 = 45 ∧ fermatModuli 3 = 101 := by decide

/-! ### Corrections recorded in the errata -/

/-- `χ/24` is not an integer for every Calabi–Yau fourfold: the sextic has `χ = 2610`. -/
theorem tadpole_not_integral : ¬ ((24 : ℤ) ∣ fermatEuler 4) := by decide

/-- The Hodge relation of a Calabi–Yau fourfold, `h^{2,2} = 44 + 4h^{1,1} + 4h^{3,1} - 2h^{2,1}`,
and `χ = 6(8 + h^{1,1} + h^{3,1} - h^{2,1})`, checked on the sextic
(`h^{1,1} = 1`, `h^{2,1} = 0`, `h^{3,1} = 426`, `h^{2,2} = 1752`). -/
theorem sextic_hodge :
    (1752 : ℤ) = 44 + 4 * 1 + 4 * 426 - 2 * 0 ∧
    (2610 : ℤ) = 4 + 2 * 1 - 4 * 0 + 2 * 426 + 1752 ∧
    (2610 : ℤ) = 6 * (8 + 1 + 426 - 0) := by decide

/-- The Euler number of a Calabi–Yau manifold of odd dimension need not vanish:
the quintic threefold has `χ = -200`. -/
theorem odd_dim_euler_nonzero : fermatEuler 3 ≠ 0 := by decide

/-- `ℙ⁷[2,2,2,2]` is a threefold (`7 - 4 = 3`, `2+2+2+2 = 7+1`), with
`c₃ = [H³] (1+H)^8 (1+2H)^{-4} = -8 H³` and degree `16`, so `χ = -128`. -/
theorem four_quadrics :
    7 - 4 = 3 ∧ 2 + 2 + 2 + 2 = 7 + 1 ∧
    (56 + 28 * (-8) + 8 * 40 + (-160) : ℤ) = -8 ∧ (-8 : ℤ) * 16 = -128 := by decide

/-- A complete intersection of `c` hypersurfaces of degrees `dᵢ` in `ℙ^{n+c}` is Calabi–Yau
when `∑ dᵢ = n + c + 1`; the cubic–quadric intersection in `ℙ⁴` is a K3 surface. -/
theorem k3_23 : 2 + 3 = 2 + 2 + 1 := by decide

/-! ### Toric intersection numbers on `ℙ(1,1,1,3)` -/

/-- The rays `v₀ = (-1,-1,-3)`, `v₁ = e₁`, `v₂ = e₂` span a cone of multiplicity `3`,
so `D₀ D₁ D₂ = 1/3`; with `H = D₁` and the sextic `X ∼ 6H`, `H² · X = 6 · (1/3) = 2`. -/
theorem p1113_cone : Matrix.det !![(-1 : ℤ), -1, -3; 1, 0, 0; 0, 1, 0] = -3 := by
  simp [Matrix.det_fin_three]

theorem p1113_degree : (6 : ℚ) * (1 / 3) = 2 := by norm_num

/-! ### Yau–Zaslow numbers -/

/-- Truncated power series as coefficient lists. -/
def psMul (N : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range N).map fun k =>
    ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

/-- `1/(1 - q^m) = ∑ q^{mk}` truncated at `N`. -/
def geom (N m : ℕ) : List ℤ := (List.range N).map fun k => if k % m = 0 then 1 else 0

/-- `∏_{m ≥ 1} (1 - q^m)^{-24}` truncated at `N`. -/
def yauZaslow (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun acc m =>
    (List.range 24).foldl (fun acc' _ => psMul N acc' (geom N (m + 1))) acc) (1 :: List.replicate (N - 1) 0)

/-- The Yau–Zaslow counts of rational curves on K3 surfaces: `1, 24, 324, 3200, 25650, 176256`. -/
theorem yau_zaslow : yauZaslow 6 = [1, 24, 324, 3200, 25650, 176256] := by decide +kernel

/-! ### Fujiki constants of Hilbert schemes of points on a K3 surface -/

/-- `c(S^{[n]}) = (2n)!/(n! 2^n) = (2n-1)!!`. -/
theorem fujiki : (List.range 5).map (fun n => Nat.factorial (2 * (n + 1)) /
    (Nat.factorial (n + 1) * 2 ^ (n + 1))) = [1, 3, 15, 105, 945] := by decide

end HodgeToricK3
