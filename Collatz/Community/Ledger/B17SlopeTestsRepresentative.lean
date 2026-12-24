import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsGrid

/-!
# B17 slope tests: representative-ratio factor

Staged slice of part `lean-cc7e8bd0014a`.  The representative
factor from n-08b6c0ba28 §1 keeps a grid hit below `3.902 < 4`.
-/

namespace B17SlopeTests

/-- The representative-ratio factor from n-08b6c0ba28 §1 keeps a grid
hit below `3.902 < 4`: if `0 ≤ v ≤ 3.90120513` and the representative
ratio `r` is at most `v` times the factor, then `r < 3.902`. -/
theorem representative_hit_lt (v r : ℚ) (hv0 : 0 ≤ v)
    (hv : v ≤ 390120513 / 100000000)
    (hr : r ≤ v * ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48)) :
    r < 3902 / 1000 := by
  have hfactor : (0 : ℚ) ≤ (1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48 :=
    mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 48)
  have hpow : (1 + 1 / 60000000 : ℚ) ^ 48 ≤ 1 + 48 / 30000000 := by
    have key : ∀ n : ℕ, n ≤ 48 →
        (1 + 1 / 60000000 : ℚ) ^ n ≤ 1 + n / 30000000 := by
      intro n
      induction n with
      | zero => intro _; norm_num
      | succ n ih =>
        intro hn
        have ih' := ih (Nat.le_of_succ_le hn)
        have hn' : (n : ℚ) ≤ 48 := by exact_mod_cast Nat.le_of_succ_le hn
        calc (1 + 1 / 60000000 : ℚ) ^ (n + 1)
            = (1 + 1 / 60000000) ^ n * (1 + 1 / 60000000) := pow_succ _ _
          _ ≤ (1 + n / 30000000) * (1 + 1 / 60000000) :=
              mul_le_mul_of_nonneg_right ih' (by norm_num)
          _ ≤ 1 + ((n : ℚ) + 1) / 30000000 := by
              nlinarith [hn']
          _ = 1 + ((n + 1 : ℕ) : ℚ) / 30000000 := by
              push_cast
              ring
    exact key 48 le_rfl
  have hnum : (390120513 / 100000000 : ℚ) *
      ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) < 3902 / 1000 := by
    have h1 : (390120513 / 100000000 : ℚ) *
        ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) ≤
        (390120513 / 100000000) *
          ((1 + 2 / 1000000000) * (1 + 48 / 30000000)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    refine lt_of_le_of_lt h1 (by norm_num)
  calc r ≤ v * ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) := hr
    _ ≤ (390120513 / 100000000) *
        ((1 + 2 / 1000000000) * (1 + 1 / 60000000) ^ 48) :=
      mul_le_mul_of_nonneg_right hv hfactor
    _ < 3902 / 1000 := hnum

end B17SlopeTests

#print axioms B17SlopeTests.representative_hit_lt
