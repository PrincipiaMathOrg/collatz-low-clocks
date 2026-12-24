import Mathlib

/- First actual original purchase on a polynomial population:
window/count core. Staged slice of lean-90213faf7c88. The concrete
shortened-trit obstruction, paid extension of negative r-bit V
classes, physical first-purchase clocks, and the 1/sqrt(s)
two-arm upper tail are NOT established here. This file proves the
exact arithmetic layer stated in the part: for K = 3r + 172 the
clock window K + 225 + r < tau <= K + 5923 + 144r has width
5698 + 143r; the extension length s = 5698 + 144r exceeds the
window width by r; twice the middle binomial in r-1 is at most
2^r; and the abstract union-bound count for N_r cap P_(Ar).
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.FirstPurchaseWindowCore

/-- Clock window width: (K + 5923 + 144r) - (K + 225 + r)
= 5698 + 143r, for K = 3r + 172 (in fact for any K). -/
theorem window_width (K r : ℕ) :
    K + 5923 + 144 * r - (K + 225 + r) = 5698 + 143 * r := by omega

/-- Window endpoints at K = 3r + 172 in closed form. -/
theorem window_endpoints (r : ℕ) :
    (3 * r + 172) + 225 + r = 4 * r + 397 ∧
      (3 * r + 172) + 5923 + 144 * r = 147 * r + 6095 := by
  constructor <;> omega

/-- Extension length s = 5698 + 144r exceeds window width by r. -/
theorem extension_excess (r : ℕ) :
    5698 + 144 * r = (5698 + 143 * r) + r := by omega

/-- Any clock in the window is at most 147r + 6095 and the
window is nonempty. -/
theorem window_nonempty (r : ℕ) :
    4 * r + 397 < 147 * r + 6095 := by omega

/-- Twice the middle binomial coefficient in r-1 does not exceed
2^r for r >= 1: the claimed population fits inside all r-bit
classes. -/
theorem twice_middle_binom_le {r : ℕ} (hr : 1 ≤ r) :
    2 * Nat.choose (r - 1) ((r - 1) / 2) ≤ 2 ^ r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  show 2 * Nat.choose r (r / 2) ≤ 2 ^ (r + 1)
  have h : Nat.choose r (r / 2) ≤ 2 ^ r := by
    rw [← Nat.sum_range_choose r]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  calc 2 * Nat.choose r (r / 2) ≤ 2 * 2 ^ r := by omega
    _ = 2 ^ (r + 1) := by rw [pow_succ]; ring

/-- Abstract union-bound count: if each of m classes contributes
at most c clocks, the union has at most m * c clocks. -/
theorem union_bound_count {α : Type} [DecidableEq α]
    (S : Finset (Finset α)) (c : ℕ)
    (h : ∀ A ∈ S, A.card ≤ c) :
    (S.biUnion id).card ≤ S.card * c := by
  calc (S.biUnion id).card ≤ ∑ A ∈ S, A.card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ S, c := Finset.sum_le_sum h
    _ = S.card * c := by simp [Finset.sum_const]

/-- Abstract population chain: a lower bound of twice the middle
binomial distinct clocks inside the window gives a first clock
no later than the window top. Concrete instantiation remains. -/
theorem first_clock_le {r firstClock : ℕ}
    (h : firstClock ≤ 147 * r + 6095) :
    firstClock ≤ (3 * r + 172) + 5923 + 144 * r := by omega

end CollatzConjecture.FirstPurchaseWindowCore
