import Collatz.Community.Ledger.DonorHorizonDecoderCore

namespace DonorHorizonWindowCore

/-- Fourth staged slice, 370 donor horizon
(lean-37dc3911322d): horizon window arithmetic. The
first possible clock after the `H ≤ 68` obstruction is
69; 370 classes split by orientation bound each side;
40-bit tree has `2^40` leaves and pruning to at most
370 survivors is a strict reduction. Decoder pruning,
unique exponent and density connection unproved;
neither open step discharged, Collatz not proved. -/
theorem first_clock {H : Nat} (h : 68 < H) : 69 ≤ H := by omega

theorem orientation_split {a b : Nat} (h : a + b = 370) :
    a ≤ 370 ∧ b ≤ 370 := by omega

theorem tree_leaves : 2 ^ 40 = 1099511627776 := by norm_num

theorem pruning_reduction {s : Nat} (h : s ≤ 370) :
    s < 2 ^ 40 := by
  have : (370 : Nat) < 2 ^ 40 := by norm_num
  omega

theorem package {H a b s : Nat} (hH : 68 < H)
    (hab : a + b = 370) (hs : s ≤ 370) :
    69 ≤ H ∧ a ≤ 370 ∧ s < 2 ^ 40 :=
  ⟨first_clock hH, (orientation_split hab).1, pruning_reduction hs⟩

end DonorHorizonWindowCore
