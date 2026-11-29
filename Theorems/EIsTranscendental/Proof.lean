import Theorems.EIsTranscendental.A

/-!
# e is transcendental — proof (Hermite's argument)

We use Mathlib's analytic half of Lindemann–Weierstrass,
`LindemannWeierstrass.exp_polynomial_approx`, which gives, for an integer polynomial `f` with
`f(0) ≠ 0` and every large prime `p`, an integer `nₚ` with `p ∤ nₚ` and an integer polynomial
`gₚ` such that `|nₚ e^r - p gₚ(r)| ≤ c^p / (p-1)!` at every root `r` of `f`.

Take `f = (X - 1)(X - 2)⋯(X - N)`. If `a₀ + a₁ e + ⋯ + a_N e^N = 0` with `a₀ ≠ 0`, then
`M = nₚ a₀ + p ∑ aₖ gₚ(k)` is an integer not divisible by `p` (so `|M| ≥ 1`), yet
`M = -∑ aₖ (nₚ e^k - p gₚ(k))` is smaller than `1` for large `p`.
-/

namespace TuriMath.EIsTranscendental

open Polynomial LindemannWeierstrass
open scoped Nat

/-- Hermite's core: no integer relation `∑ aᵢ eⁱ = 0` with `a₀ ≠ 0`. -/
theorem core (a : ℕ → ℤ) (N : ℕ) (ha0 : a 0 ≠ 0)
    (hsum : ∑ i ∈ Finset.range (N + 1), (a i : ℂ) * Complex.exp i = 0) : False := by
  set f : ℤ[X] := ∏ k ∈ Finset.range N, (X - C ((k : ℤ) + 1)) with hf_def
  have hf0 : f.eval 0 ≠ 0 := by
    rw [hf_def, eval_prod, Finset.prod_ne_zero_iff]
    intro k _
    simp only [eval_sub, eval_X, eval_C]
    omega
  have hfne : f ≠ 0 := fun h => hf0 (by rw [h, eval_zero])
  have hroot : ∀ k ∈ Finset.range N, ((k : ℂ) + 1) ∈ f.aroots ℂ := by
    intro k hk
    rw [mem_aroots]
    refine ⟨hfne, ?_⟩
    rw [hf_def, map_prod, Finset.prod_eq_zero_iff]
    exact ⟨k, hk, by simp⟩
  obtain ⟨c, hc⟩ := exp_polynomial_approx f hf0
  set S : ℝ := ∑ k ∈ Finset.range N, |(a (k + 1) : ℝ)| with hS_def
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlim : Filter.Tendsto (fun n : ℕ => S * (|c| * (|c| ^ n / n !))) Filter.atTop
      (nhds 0) := by
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop |c|).const_mul |c|).const_mul S
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  obtain ⟨p, hp_ge, hp⟩ :=
    Nat.exists_infinite_primes (N0 + (f.eval 0).natAbs + (a 0).natAbs + 1)
  obtain ⟨n, hn, g, -, hg⟩ := hc p (by omega) hp
  set G : ℕ → ℤ := fun k => g.eval ((k : ℤ) + 1) with hG_def
  set M : ℤ := n * a 0 + p * ∑ k ∈ Finset.range N, a (k + 1) * G k with hM_def
  -- `M` is not divisible by `p`, hence non-zero.
  have hM : M ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ n * a 0 := by
      have : (p : ℤ) ∣ M := h0 ▸ dvd_zero _
      exact (dvd_add_left (dvd_mul_right _ _)).1 this
    rcases Int.Prime.dvd_mul' hp hdvd with h | h
    · exact hn h
    · have h' := Int.natAbs_dvd_natAbs.2 h
      simp only [Int.natAbs_natCast] at h'
      have := Nat.le_of_dvd (Int.natAbs_pos.2 ha0) h'
      omega
  -- The error terms.
  set B : ℕ → ℂ := fun k =>
    (a (k + 1) : ℂ) * (n • Complex.exp ((k : ℂ) + 1) - p • aeval ((k : ℂ) + 1) g) with hB_def
  have hev : ∀ k : ℕ, aeval ((k : ℂ) + 1) g = ((G k : ℤ) : ℂ) := by
    intro k
    have : ((k : ℂ) + 1) = algebraMap ℤ ℂ ((k : ℤ) + 1) := by simp
    rw [this, aeval_algebraMap_apply]
    simp [hG_def]
  have hMC : (M : ℂ) = -∑ k ∈ Finset.range N, B k := by
    rw [Finset.sum_range_succ'] at hsum
    have hB : ∑ k ∈ Finset.range N, B k =
        n * ∑ k ∈ Finset.range N, (a (k + 1) : ℂ) * Complex.exp ((k + 1 : ℕ) : ℂ) -
          p * ∑ k ∈ Finset.range N, (a (k + 1) : ℂ) * (G k : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [hB_def, hev, zsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [hB, hM_def]
    push_cast at hsum ⊢
    simp only [Complex.exp_zero, mul_one] at hsum
    linear_combination (n : ℂ) * hsum
  -- Size: `|M| < 1`.
  have hBle : ∀ k ∈ Finset.range N, ‖B k‖ ≤ |(a (k + 1) : ℝ)| * (|c| ^ p / (p - 1)!) := by
    intro k hk
    simp only [hB_def, norm_mul, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_left ((hg (hroot k hk)).trans ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_pow c p).le) (by positivity)
  have hsmall : ‖(M : ℂ)‖ < 1 := by
    rw [hMC, norm_neg]
    refine (norm_sum_le _ _).trans_lt ?_
    refine (Finset.sum_le_sum hBle).trans_lt ?_
    rw [← Finset.sum_mul]
    have h1 := hN0 (p - 1) (by omega)
    have hp1 : p = (p - 1) + 1 := by have := hp.one_lt; omega
    rw [hp1, pow_succ] at *
    simp only [Nat.add_sub_cancel] at h1 ⊢
    calc S * (|c| ^ (p - 1) * |c| / (p - 1)!) = S * (|c| * (|c| ^ (p - 1) / (p - 1)!)) := by
          ring
      _ < 1 := h1
  rw [Complex.norm_intCast] at hsmall
  have : (1 : ℝ) ≤ |(M : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  linarith

/-- **e is transcendental** (Hermite, 1873). -/
theorem main : A.Statement := by
  unfold A.Statement
  rintro ⟨q, hq, hroot⟩
  -- Strong induction on the degree: divide out powers of `X` until `q.coeff 0 ≠ 0`.
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
  by_cases h0 : q.coeff 0 = 0
  · have hX : q = X * q.divX := by
      have := X_mul_divX_add q
      rw [h0, C_0, add_zero] at this
      exact this.symm
    have hd : q.divX ≠ 0 := fun h' => hq (by rw [hX, h', mul_zero])
    have hr : aeval (Real.exp 1) q.divX = 0 := by
      rw [hX, map_mul, aeval_X] at hroot
      exact (mul_eq_zero.1 hroot).resolve_left (Real.exp_pos 1).ne'
    have hpos : 0 < q.natDegree := by
      by_contra hz
      apply hd
      rw [divX_eq_zero_iff]
      exact eq_C_of_natDegree_eq_zero (by omega)
    exact ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega) q.divX hd hr rfl
  · apply core (fun i => q.coeff i) q.natDegree h0
    have hC := congrArg (fun x : ℝ => (x : ℂ)) hroot
    simp only [aeval_eq_sum_range, Algebra.smul_def, algebraMap_int_eq, eq_intCast,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow,
      Complex.ofReal_zero] at hC
    rw [← hC]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_nat_mul, mul_one]

end TuriMath.EIsTranscendental
