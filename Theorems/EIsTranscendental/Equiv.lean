import Theorems.EIsTranscendental.A
import Theorems.EIsTranscendental.B

namespace TuriMath.EIsTranscendental

open Polynomial

/-- Statement A (`Transcendental ℤ (exp 1)`) and statement B (coefficient-list form) agree.
Each direction takes the other statement as hypothesis. -/
theorem equiv : A.Statement ↔ B.Statement := by
  unfold A.Statement B.Statement
  constructor
  · -- A → B: turn the coefficient list into a polynomial `∑ C (c i) * X^i`.
    intro h n c ⟨i, hi, hci⟩ hsum
    apply h
    refine ⟨∑ j ∈ Finset.range (n + 1), C (c j) * X ^ j, ?_, ?_⟩
    · intro h0
      have : (∑ j ∈ Finset.range (n + 1), C (c j) * X ^ j : ℤ[X]).coeff i = c i := by
        simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) hn
      rw [h0] at this
      exact hci (by simpa using this.symm)
    · simpa only [map_sum, map_mul, map_pow, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, map_intCast] using hsum
  · -- B → A: read off the coefficients of a polynomial.
    rintro h ⟨p, hp, hroot⟩
    apply h p.natDegree (fun i => p.coeff i)
    · exact ⟨p.natDegree, le_rfl, by simpa using hp⟩
    · rw [aeval_eq_sum_range] at hroot
      simpa [Algebra.smul_def, zsmul_eq_mul] using hroot

end TuriMath.EIsTranscendental
