import Collatz.Community.Ledger.LocalFinitenessCapCore

/- Local finiteness (lean-b2bb26e34e40), staged fifth slice.
   Attained-minimum layer over the landed cap core: the lap fee
   sequence attains its positive minimum at lap zero, is bounded
   below by that value, and the capped index set is nonempty
   exactly when the initial fee fits under the cap. This is the
   abstract "positive attained F" shape. NOT established here:
   the signed extrapolation, stock_floor / positive_period
   instantiation, or attained F in situ. Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessAttainedCore

open CollatzConjecture.LocalFinitenessVisitCore
open CollatzConjecture.LocalFinitenessCapCore

/-- Powers of a factor above one stay at least one. -/
theorem one_le_pow_of_one_lt {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (1 : ℝ) ≤ q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hq0 : (0 : ℝ) ≤ q := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ q ^ k * q :=
        mul_le_mul ih (le_of_lt hq) (by norm_num) (by positivity)

/-- Every lap fee is at least the initial fee. -/
theorem fee0_le_fee {fee0 q : ℝ} (hf : 0 < fee0) (hq : 1 < q)
    (k : ℕ) : fee0 ≤ fee0 * q ^ k := by
  have h := one_le_pow_of_one_lt hq k
  calc fee0 = fee0 * 1 := by ring
  _ ≤ fee0 * q ^ k :=
      mul_le_mul_of_nonneg_left h (le_of_lt hf)

/-- The fee minimum is attained, at lap zero, and positive. -/
theorem fee_min_attained {fee0 q : ℝ} (hf : 0 < fee0)
    (hq : 1 < q) :
    ∃ k : ℕ, 0 < fee0 * q ^ k ∧
      ∀ m : ℕ, fee0 * q ^ k ≤ fee0 * q ^ m := by
  refine ⟨0, by simpa using hf, fun m => ?_⟩
  simpa using fee0_le_fee hf hq m

/-- Capped index set nonempty iff the initial fee fits. -/
theorem capped_nonempty_iff {fee0 q cap : ℝ} (hf : 0 < fee0)
    (hq : 1 < q) :
    (∃ k : ℕ, fee0 * q ^ k ≤ cap) ↔ fee0 ≤ cap := by
  constructor
  · rintro ⟨k, hk⟩
    exact le_trans (fee0_le_fee hf hq k) hk
  · intro h
    exact ⟨0, by simpa using h⟩

/-- If the initial fee exceeds the cap, no lap is capped. -/
theorem no_capped_of_cap_lt {fee0 q cap : ℝ} (hf : 0 < fee0)
    (hq : 1 < q) (h : cap < fee0) (k : ℕ) :
    cap < fee0 * q ^ k :=
  lt_of_lt_of_le h (fee0_le_fee hf hq k)

/-- Package: attained positive minimum plus capped finiteness. -/
theorem attained_finite_package {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    (∃ k : ℕ, 0 < fee0 * q ^ k ∧
      ∀ m : ℕ, fee0 * q ^ k ≤ fee0 * q ^ m) ∧
    {k : ℕ | fee0 * q ^ k ≤ cap}.Finite :=
  ⟨fee_min_attained hf hq, capped_visits_finite hf hq⟩

end CollatzConjecture.LocalFinitenessAttainedCore
