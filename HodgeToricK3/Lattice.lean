import Mathlib

/-!
# The K3 lattice

The second cohomology of a K3 surface is the lattice `U³ ⊕ E₈(-1)²`.
We check that it is an even lattice of rank 22 with determinant `-1`
(so it is unimodular), and that `E₈` is positive definite, which gives
the signature `(3, 19)`: the three hyperbolic planes contribute `(1,1)` each
and the two copies of `E₈(-1)` are negative definite of rank 16.
-/

namespace HodgeToricK3

open Matrix

/-- The hyperbolic plane `U`. -/
def U : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The `E₈` Cartan matrix (positive definite, even, unimodular). -/
abbrev E8 : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

theorem U_det : U.det = -1 := by
  simp [U, Matrix.det_fin_two]

theorem E8_det : E8.det = 1 := CartanMatrix.E₈_det

theorem E8neg_det : (-E8).det = 1 := by
  rw [Matrix.det_neg, E8_det]; norm_num

/-- `U ⊕ U ⊕ U`. -/
def U3 : Matrix (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℤ :=
  fromBlocks U 0 0 (fromBlocks U 0 0 U)

/-- `E₈(-1) ⊕ E₈(-1)`. -/
def E8neg2 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℤ :=
  fromBlocks (-E8) 0 0 (-E8)

/-- The K3 lattice `U³ ⊕ E₈(-1)²`, a symmetric integer matrix of size 22. -/
def K3 : Matrix ((Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 8 ⊕ Fin 8))
    ((Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 8 ⊕ Fin 8)) ℤ :=
  fromBlocks U3 0 0 E8neg2

theorem K3_rank : Fintype.card ((Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 8 ⊕ Fin 8)) = 22 := by
  simp

theorem U3_det : U3.det = -1 := by
  simp [U3, Matrix.det_fromBlocks_zero₂₁, U_det]

theorem E8neg2_det : E8neg2.det = 1 := by
  simp [E8neg2, Matrix.det_fromBlocks_zero₂₁, E8neg_det]

/-- The K3 lattice is unimodular: its Gram determinant is `-1`. -/
theorem K3_det : K3.det = -1 := by
  simp [K3, Matrix.det_fromBlocks_zero₂₁, U3_det, E8neg2_det]

theorem U_isSymm : U.IsSymm := by decide

theorem K3_isSymm : K3.IsSymm := by
  have hE : E8.IsSymm := CartanMatrix.E_isSymm 8
  have hU := U_isSymm
  simp only [K3, U3, E8neg2, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_neg] at *
  rw [hU, hE]

/-- The K3 lattice is even: every diagonal entry is even. -/
theorem K3_even (i : (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ⊕ (Fin 8 ⊕ Fin 8)) : Even (K3 i i) := by
  rcases i with (a | b | c) | (d | e)
  · fin_cases a <;> decide
  · fin_cases b <;> decide
  · fin_cases c <;> decide
  · simp [K3, E8neg2, CartanMatrix.E_diag]
  · simp [K3, E8neg2, CartanMatrix.E_diag]

/-- The `E₈` quadratic form is a sum of squares with positive weights
(its `LDLᵀ` decomposition); the weights multiply to `det E₈ = 1`. -/
theorem E8_quadratic_sos (x : Fin 8 → ℚ) :
    (x ⬝ᵥ ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ x)) =
      2 * (x 0 - 1/2 * x 2) ^ 2 + 2 * (x 1 - 1/2 * x 3) ^ 2
      + 3/2 * (x 2 - 2/3 * x 3) ^ 2 + 5/6 * (x 3 - 6/5 * x 4) ^ 2
      + 4/5 * (x 4 - 5/4 * x 5) ^ 2 + 3/4 * (x 5 - 4/3 * x 6) ^ 2
      + 2/3 * (x 6 - 3/2 * x 7) ^ 2 + 1/2 * (x 7) ^ 2 := by
  simp only [E8, CartanMatrix.E_eight_eq]
  simp [dotProduct, mulVec, Fin.sum_univ_succ]
  ring

/-- `E₈` is positive definite over `ℚ`. -/
theorem E8_posDef (x : Fin 8 → ℚ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ ((E8.map (Int.cast : ℤ → ℚ)) *ᵥ x) := by
  rw [E8_quadratic_sos]
  by_contra h
  replace h := not_lt.mp h
  apply hx
  have k0 := sq_nonneg (x 0 - 1/2 * x 2)
  have k1 := sq_nonneg (x 1 - 1/2 * x 3)
  have k2 := sq_nonneg (x 2 - 2/3 * x 3)
  have k3 := sq_nonneg (x 3 - 6/5 * x 4)
  have k4 := sq_nonneg (x 4 - 5/4 * x 5)
  have k5 := sq_nonneg (x 5 - 4/3 * x 6)
  have k6 := sq_nonneg (x 6 - 3/2 * x 7)
  have k7 := sq_nonneg (x 7)
  have z7 : x 7 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z6 : x 6 - 3/2 * x 7 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z5 : x 5 - 4/3 * x 6 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z4 : x 4 - 5/4 * x 5 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z3 : x 3 - 6/5 * x 4 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z2 : x 2 - 2/3 * x 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z1 : x 1 - 1/2 * x 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have z0 : x 0 - 1/2 * x 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
  have y6 : x 6 = 0 := by linarith
  have y5 : x 5 = 0 := by linarith
  have y4 : x 4 = 0 := by linarith
  have y3 : x 3 = 0 := by linarith
  have y2 : x 2 = 0 := by linarith
  have y1 : x 1 = 0 := by linarith
  have y0 : x 0 = 0 := by linarith
  funext i
  fin_cases i <;> simp [y0, y1, y2, y3, y4, y5, y6, z7]

/-- The hyperbolic plane has signature `(1,1)`: `e+f` has square `2`, `e-f` has square `-2`,
and they are orthogonal. -/
theorem U_signature :
    (![1, 1] ⬝ᵥ (U *ᵥ ![1, 1]) = 2) ∧ (![1, -1] ⬝ᵥ (U *ᵥ ![1, -1]) = -2) ∧
      (![1, 1] ⬝ᵥ (U *ᵥ ![1, -1]) = 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end HodgeToricK3
