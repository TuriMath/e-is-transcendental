import Mathlib

/-!
# e is transcendental — statement A (Noether)

Source (issue TuriMath/e-is-transcendental#1, Wikipedia "Transcendental number"):
> A transcendental number is a real or complex number that is not algebraic: that is, not the
> root of a non-zero polynomial with integer coefficients. … The first number to be proven
> transcendental … was e, by Charles Hermite in 1873.
-/

namespace TuriMath.EIsTranscendental.A

/-- **e is transcendental.**

Mapping from the source quote to the Lean, one line each:
* "e" ↦ `Real.exp 1` (Mathlib's real exponential at 1; the issue fixes e = exp 1).
* "real … number" ↦ the ambient type is `ℝ`; e is real, so no need to pass to `ℂ`.
* "polynomial with integer coefficients" ↦ `Polynomial ℤ`, i.e. the base ring of
  `Transcendental`/`IsAlgebraic` is `ℤ` (not `ℚ`; the source says integer coefficients).
* "non-zero polynomial" ↦ the `p ≠ 0` in Mathlib's `IsAlgebraic`.
* "the root of" ↦ `Polynomial.aeval (Real.exp 1) p = 0` in Mathlib's `IsAlgebraic`.
* "not algebraic" / "transcendental" ↦ Mathlib's `Transcendental ℤ x`, defined as `¬ IsAlgebraic ℤ x`.
-/
def Statement : Prop := Transcendental ℤ (Real.exp 1)

/-! ## Sanity section

The statement has no hypotheses, so there is nothing to show jointly satisfiable.
Instead, two checks that the Mathlib vocabulary means what the mapping comment says. -/

/-- Unfolded, `Statement` says literally: no non-zero integer polynomial has `exp 1` as a root. -/
example : Statement ↔ ∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval (Real.exp 1) p ≠ 0 := by
  unfold Statement Transcendental IsAlgebraic
  constructor
  · intro h p hp hroot
    exact h ⟨p, hp, hroot⟩
  · rintro h ⟨p, hp, hroot⟩
    exact h p hp hroot

/-- The notion is not vacuous: a rational number such as `2` is algebraic over `ℤ`
(root of `X - 2`), so `Transcendental ℤ` genuinely excludes some reals. -/
example : ¬ Transcendental ℤ (2 : ℝ) := by
  intro h
  apply h
  refine ⟨Polynomial.X - Polynomial.C 2, Polynomial.X_sub_C_ne_zero 2, ?_⟩
  simp [map_ofNat]

end TuriMath.EIsTranscendental.A
