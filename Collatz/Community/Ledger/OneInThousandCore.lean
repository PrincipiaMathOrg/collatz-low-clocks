import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.OneInThousandCore

/- Abstract density core for lean-922b74d37163
(one-in-a-thousand bound for authentic original H1
Source). Proved: (1) if four nonnegative totals sum to
less than `10^9`, their density over `10^12` is less
than `1/1000`; (2) finset fee totals bound density;
(3) Source parent congruence `82 + 576*q ≡ 82 [MOD 576]`;
(4) upward rounding: `a ≤ Nat.ceil a` for reals.
NOT proved here: occurrence fees, H2 Keep hull, 867
parent books, DirectImages, exceptional forms, owner
conditioning. Collatz is not proved. -/

theorem density_lt {a b c d : ℝ}
    (h : a + b + c + d < 10 ^ 9) :
    (a + b + c + d) / 10 ^ 12 < 1 / 1000 := by
  have hpos : (0:ℝ) < 10 ^ 12 := by norm_num
  rw [div_lt_iff₀ hpos]
  nlinarith [h]

theorem fee_total_density {ι : Type*} (s : Finset ι)
    {fee : ι → ℝ} {total : ℝ}
    (h : ∑ i ∈ s, fee i ≤ total) (htotal : total < 10 ^ 9) :
    (∑ i ∈ s, fee i) / 10 ^ 12 < 1 / 1000 := by
  have hpos : (0:ℝ) < 10 ^ 12 := by norm_num
  have hlt : ∑ i ∈ s, fee i < 10 ^ 9 := lt_of_le_of_lt h htotal
  rw [div_lt_iff₀ hpos]
  nlinarith [hlt]

theorem source_parent_mod (q : ℕ) :
    (82 + 576 * q) % 576 = 82 := by
  rw [Nat.add_mul_mod_self_left]

theorem ceil_ge (a : ℝ) : a ≤ Nat.ceil a :=
  Nat.le_ceil a

end CollatzConjecture.OneInThousandCore
