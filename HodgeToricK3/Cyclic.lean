import Mathlib
import HodgeToricK3.Nikulin

/-!
# Cyclic iteration of K3 towers

Algebraic and finite statements behind the cyclic-iterated structure of K3 towers:

* the Kummer relation `h(S(18,4)) = h(E)²` between Hodge vectors, valid in every commutative
  ring in which `s² = uv`;
* the Betti values `(εA, εB, εC)` of the base pairs `S(r,a)` and the inequalities
  `|εB| < εA`, `0 < εC < εA`, `15 ≤ εA ≤ 44` (with `44` only for `(18,0)` and `15` only for
  `(11,11)`), and `b = 24` for every K3 surface;
* the growth bound `2 b < 4 ∏ εA` for towers of any length;
* the total Betti numbers of elliptic towers, their linear recurrence and the exact
  two-step law `b(E^{2k}) = 6 b(E^{2k-1})`.
-/

namespace HodgeToricK3

/-! ## The Kummer relation -/

/-- First component: `A(E)² = A(S(18,4))` when `s² = uv`. -/
theorem kummer_relation_A {R : Type*} [CommRing R] (u v s : R) (hs : s ^ 2 = u * v) :
    (1 + u * v + s * 4) ^ 2 = (1 + 18 * (u * v) + (u * v) ^ 2) + s * (8 * (1 + u * v)) := by
  linear_combination 16 * hs

/-- Second component: `B(E)² = B(S(18,4))` when `s² = uv`. -/
theorem kummer_relation_B {R : Type*} [CommRing R] (u v s : R) (hs : s ^ 2 = u * v) :
    (1 + u * v - s * 4) ^ 2 = (1 + 18 * (u * v) + (u * v) ^ 2) - s * (8 * (1 + u * v)) := by
  linear_combination 16 * hs

/-- Third component: `C(E)² = C(S(18,4))`. -/
theorem kummer_relation_C {R : Type*} [CommRing R] (u v : R) :
    (u + v) ^ 2 = u ^ 2 + v ^ 2 + (20 - 18) * (u * v) := by
  ring

/-- The fixed divisor of `S(18,4)` has `k + 1 = 8` components and genus `0`. -/
theorem kummer_fixed_data : rationalCurves 18 4 + 1 = 8 ∧ genus 18 4 = 0 := by decide

/-! ## Betti values of the base pairs -/

/-- `εA = b(Y) + b(D)` for `S(r,a)`. -/
def bettiA (r a : ℕ) : ℤ := r + 26 - 2 * a
/-- `εB = b(Y) - b(D)` for `S(r,a)`. -/
def bettiB (r a : ℕ) : ℤ := r + 2 * a - 22
/-- `εC = b⁻` for `S(r,a)`. -/
def bettiC (r _a : ℕ) : ℤ := 22 - r

/-- The `63` pairs `(r,a)` of base K3 pairs (all Nikulin pairs except `(10,10)`). -/
def basePairs : List (ℕ × ℕ) :=
  ((nikulinTriples.map fun t => (t.1, t.2.1)).dedup).filter (· ≠ (10, 10))

theorem basePairs_length : basePairs.length = 63 := by decide +kernel

/-- Every K3 surface has total Betti number `24`: `εA + εB + 2 εC = 48`. -/
theorem k3_total_betti (r a : ℕ) : bettiA r a + bettiB r a + 2 * bettiC r a = 48 := by
  simp only [bettiA, bettiB, bettiC]; ring

/-- The inequalities of the Betti values for all `63` base pairs. -/
theorem betti_inequalities : ∀ p ∈ basePairs,
    |bettiB p.1 p.2| < bettiA p.1 p.2 ∧ 0 < bettiC p.1 p.2 ∧ bettiC p.1 p.2 < bettiA p.1 p.2 ∧
    15 ≤ bettiA p.1 p.2 ∧ bettiA p.1 p.2 ≤ 44 := by
  decide +kernel

/-- `εA = 44` only for `(18,0)` and `εA = 15` only for `(11,11)`. -/
theorem bettiA_extremes : ∀ p ∈ basePairs,
    (bettiA p.1 p.2 = 44 ↔ p = (18, 0)) ∧ (bettiA p.1 p.2 = 15 ↔ p = (11, 11)) := by
  decide +kernel

/-! ## The growth bound for towers of any length -/

/-- Products over a non-empty tower keep `|εB| < εA` and `0 < εC < εA`. -/
theorem prod_bounds : ∀ (l : List (ℤ × ℤ × ℤ)), l ≠ [] →
    (∀ t ∈ l, |t.2.1| < t.1 ∧ 0 < t.2.2 ∧ t.2.2 < t.1) →
    |(l.map fun t => t.2.1).prod| < (l.map fun t => t.1).prod ∧
    0 < (l.map fun t => t.2.2).prod ∧
    (l.map fun t => t.2.2).prod < (l.map fun t => t.1).prod
  | [], h, _ => absurd rfl h
  | [t], _, H => by
      obtain ⟨h1, h2, h3⟩ := H t (by simp)
      simpa using And.intro h1 (And.intro h2 h3)
  | t :: s :: l, _, H => by
      obtain ⟨h1, h2, h3⟩ := H t (by simp)
      obtain ⟨i1, i2, i3⟩ := prod_bounds (s :: l) (by simp) (fun x hx => H x (by simp [hx]))
      have e1 : ((t :: s :: l).map fun t => t.2.1).prod
          = t.2.1 * ((s :: l).map fun t => t.2.1).prod := by simp
      have e2 : ((t :: s :: l).map fun t => t.1).prod
          = t.1 * ((s :: l).map fun t => t.1).prod := by simp
      have e3 : ((t :: s :: l).map fun t => t.2.2).prod
          = t.2.2 * ((s :: l).map fun t => t.2.2).prod := by simp
      rw [e1, e2, e3, abs_mul]
      exact ⟨mul_lt_mul'' h1 i1 (abs_nonneg _) (abs_nonneg _), mul_pos h2 i2,
        mul_lt_mul'' h3 i3 h2.le i2.le⟩

/-- The growth bound: `2 b = εA + εB + 2 εC < 4 εA` for every tower. -/
theorem growth_bound (l : List (ℤ × ℤ × ℤ)) (hl : l ≠ [])
    (H : ∀ t ∈ l, |t.2.1| < t.1 ∧ 0 < t.2.2 ∧ t.2.2 < t.1) :
    (l.map fun t => t.1).prod + (l.map fun t => t.2.1).prod + 2 * (l.map fun t => t.2.2).prod
      < 4 * (l.map fun t => t.1).prod := by
  obtain ⟨h1, -, h3⟩ := prod_bounds l hl H
  have := le_abs_self ((l.map fun t => t.2.1).prod)
  linarith

/-! ## Elliptic towers -/

/-- Twice the total Betti number of `E^{⊗n}`: `6ⁿ + (-2)ⁿ + 2·2ⁿ`. -/
def twoBettiE (n : ℕ) : ℤ := 6 ^ n + (-2) ^ n + 2 * 2 ^ n

theorem twoBettiE_values :
    (List.range 11).map twoBettiE =
      [4, 8, 48, 224, 1344, 7808, 46848, 280064, 1680384, 10078208, 60469248] := by
  decide +kernel

theorem twoBettiE_20 : twoBettiE 20 = 2 * 1828079221604352 := by
  norm_num [twoBettiE]

/-- The linear recurrence with characteristic polynomial `(t-6)(t+2)(t-2)`. -/
theorem twoBettiE_recurrence (n : ℕ) :
    twoBettiE (n + 3) = 6 * twoBettiE (n + 2) + 4 * twoBettiE (n + 1) - 24 * twoBettiE n := by
  simp only [twoBettiE, pow_succ]
  ring

private theorem pow_even_odd (k : ℕ) :
    (6 : ℤ) ^ (2 * k) = 36 ^ k ∧ (-2 : ℤ) ^ (2 * k) = 4 ^ k ∧ (2 : ℤ) ^ (2 * k) = 4 ^ k := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [pow_mul] <;> norm_num

/-- The two-step law, even step: `b(E^{⊗2k+2}) = 6 b(E^{⊗2k+1})`. -/
theorem two_step_even (k : ℕ) : twoBettiE (2 * k + 2) = 6 * twoBettiE (2 * k + 1) := by
  obtain ⟨a, b, c⟩ := pow_even_odd k
  simp only [twoBettiE, pow_succ, a, b, c]
  ring

/-- The two-step law, odd step: `b(E^{⊗2k+1}) = 6 b(E^{⊗2k}) - 2^{2k+3}`. -/
theorem two_step_odd (k : ℕ) :
    twoBettiE (2 * k + 1) = 6 * twoBettiE (2 * k) - 2 * 2 ^ (2 * k + 3) := by
  obtain ⟨a, b, c⟩ := pow_even_odd k
  simp only [twoBettiE, pow_succ, a, b, c]
  ring

end HodgeToricK3
