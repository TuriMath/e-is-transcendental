import Mathlib

/-!
# e is transcendental — statement B (Gauss)

Source (Wikipedia, "Transcendental number"; Freek 100, item 67):
> A transcendental number is a real or complex number that is not algebraic: that is, not the root
> of a non-zero polynomial with integer coefficients. … The first number to be proven transcendental
> … was e, by Charles Hermite in 1873.

Elementary phrasing: no polynomial is written as a `Polynomial`; a polynomial of degree at most `n`
is just its list of integer coefficients `c 0, …, c n`, and "root" means the explicit sum vanishes.

Mapping, one line per part of the quote:
* "e"                                          ↦ `Real.exp 1`
* "polynomial with integer coefficients"       ↦ `n : ℕ` and `c : ℕ → ℤ`, read as `c 0 + c 1 X + … + c n Xⁿ`
* "non-zero"                                   ↦ `∃ i ≤ n, c i ≠ 0` (some coefficient that is used is non-zero)
* "root of"                                    ↦ `∑ i ∈ Finset.range (n + 1), (c i : ℝ) * Real.exp 1 ^ i = 0`
* "not the root of any such polynomial"        ↦ for all `n`, `c`: non-zero implies the sum is `≠ 0`
* "real number" / "transcendental"             ↦ the sum is evaluated in `ℝ`; the whole `Statement`
-/

namespace TuriMath.EIsTranscendental.B

/-- e is not a root of any non-zero polynomial with integer coefficients. -/
def Statement : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℤ), (∃ i ≤ n, c i ≠ 0) →
    ∑ i ∈ Finset.range (n + 1), (c i : ℝ) * Real.exp 1 ^ i ≠ 0

/-! ## Sanity section -/

/-- The hypothesis can hold: the constant polynomial `1` (n = 0, c 0 = 1) is non-zero. -/
example : ∃ (n : ℕ) (c : ℕ → ℤ), ∃ i ≤ n, c i ≠ 0 := ⟨0, fun _ => 1, 0, le_rfl, by decide⟩

/-- The hypothesis can hold with a degree-2 polynomial `X² - 7`. -/
example : ∃ i ≤ 2, (fun k : ℕ => if k = 0 then (-7 : ℤ) else if k = 2 then 1 else 0) i ≠ 0 :=
  ⟨2, le_rfl, by decide⟩

/-- The non-zero hypothesis is needed: the zero polynomial has every number as a root. -/
example (n : ℕ) : ∑ i ∈ Finset.range (n + 1), ((0 : ℤ) : ℝ) * Real.exp 1 ^ i = 0 := by simp

/-! ## Concrete cases: the conclusion holds for small polynomials we can check by hand -/

/-- Constant polynomial 1: the sum is `1`, and `1 ≠ 0`. -/
example : ∑ i ∈ Finset.range (0 + 1), (((fun _ => 1 : ℕ → ℤ) i : ℝ)) * Real.exp 1 ^ i ≠ 0 := by
  norm_num

/-- `X - 2` (c 0 = -2, c 1 = 1): this says e - 2 ≠ 0, true since e ≈ 2.718. -/
example : ∑ i ∈ Finset.range (1 + 1),
    (((fun k => if k = 0 then (-2 : ℤ) else 1 : ℕ → ℤ) i : ℝ)) * Real.exp 1 ^ i ≠ 0 := by
  have h := Real.exp_one_gt_d9
  simp [Finset.sum_range_succ]
  intro h'
  linarith

/-- `X² - 7`: this says e² ≠ 7, true since e² ≈ 7.389. -/
example : ∑ i ∈ Finset.range (2 + 1),
    (((fun k => if k = 0 then (-7 : ℤ) else if k = 2 then 1 else 0 : ℕ → ℤ) i : ℝ)) *
      Real.exp 1 ^ i ≠ 0 := by
  have h := Real.exp_one_gt_d9
  -- `simp` writes `e ^ 2` as `Real.exp 2`; bound that from e > 2.7182818283.
  have h2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  simp [Finset.sum_range_succ]
  intro h3
  linarith

/-- `3X - 8`: this says 3e ≠ 8, true since 3e ≈ 8.155. -/
example : ∑ i ∈ Finset.range (1 + 1),
    (((fun k => if k = 0 then (-8 : ℤ) else 3 : ℕ → ℤ) i : ℝ)) * Real.exp 1 ^ i ≠ 0 := by
  have h := Real.exp_one_gt_d9
  simp [Finset.sum_range_succ]
  intro h'
  linarith

end TuriMath.EIsTranscendental.B
