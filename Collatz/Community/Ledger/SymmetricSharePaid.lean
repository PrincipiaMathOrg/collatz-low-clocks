import Collatz.Community.Ledger.TriplingSparsePaidBankShell
import Collatz.Community.Ledger.FullHorizonBallotGrowth

/-! # Paid lower banks in a dyadic shell are few

On the phase `3 ^ 8 ∣ B + 8` of the parent `B = 8 n + 2`, the landed
`TriplingSparseOneBlockTax.lower_wallet_tail` forces every paid lower one-block bank to use a
doubling count `d ≥ 3 ^ 7 - 3 = 2184` and puts the source `n` in one class modulo
`3 ^ (d + 1)`.  `TriplingSparseBankFiniteTail.paid_tail_shell` (@edwinhou) turns this into a
sum of barrier word counts.  Here that sum is evaluated with the growth lemma
`FullHorizonShare.totV_three`: in the shell `[2 ^ j, 2 ^ (j + 1))` there are at most
`6 * tot dyadicBarrier (j - 3276) + 2 * (j + 5)` live sources whose lower bank pays
(`paid_shell_le`).  Nothing here concerns the conjecture itself. -/

namespace CollatzConjecture.SymmetricShare

open Finset
open CollatzConjecture.FullHorizonOccupancy
open CollatzConjecture.FullHorizonShare

/-- `3 ^ (d + 1)` has at least `1092 + d` binary digits once `d ≥ 2184`. -/
theorem three_pow_bits (d : ℕ) (hd : 2184 ≤ d) : 2 ^ (1092 + d) ≤ 3 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide +kernel
  | succ d hd ih =>
    have e1 : 2 ^ (1092 + (d + 1)) = 2 * 2 ^ (1092 + d) := by
      rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]
    have e2 : 3 ^ (d + 1 + 1) = 3 * 3 ^ (d + 1) := by
      rw [pow_succ, Nat.mul_comm]
    rw [e1, e2]
    omega

/-- Live sources of one dyadic shell whose lower one-block bank pays, on the phase
`3 ^ 8 ∣ B + 8`. -/
theorem paid_shell_le (j : ℕ) [DecidablePred Live]
    [DecidablePred (fun n => ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))] :
    ((Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Live n ∧
      3 ^ 8 ∣ (8 * n + 2) + 8 ∧ ResistantTwoBlockNative.Buys (8 * n + 2) (8 * n + 2))).card ≤
    6 * tot dyadicBarrier (j - 3276) + 2 * (j + 5) := by
  have h := TriplingSparseBankFiniteTail.paid_tail_shell j 8
  have e : 3 ^ (8 - 1) - 3 = 2184 := by norm_num
  have hterm : ∀ d ∈ Ico (3 ^ (8 - 1) - 3) (8 * 2 ^ (j + 1) + 3).log2,
      (let Q := 3 ^ (d + 1)
       let jj := j - Q.log2
       min (2 ^ (j + 1) / Q + 1) (∑ k ∈ range (jj + 1), ballotCount dyadicBarrier jj k)) ≤
      tot dyadicBarrier (j - 1092 - d) := by
    intro d hd
    have hd0 := (Finset.mem_Ico.mp hd).1
    have hd' : 2184 ≤ d := by omega
    have hbits : 1092 + d ≤ (3 ^ (d + 1)).log2 :=
      (Nat.le_log2 (by positivity)).mpr (three_pow_bits d hd')
    show min (2 ^ (j + 1) / 3 ^ (d + 1) + 1) (tot dyadicBarrier (j - (3 ^ (d + 1)).log2)) ≤
      tot dyadicBarrier (j - 1092 - d)
    exact (min_le_right _ _).trans (totV_mono_le (by omega))
  refine h.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [e, Finset.sum_Ico_eq_sum_range]
  have hD : (8 * 2 ^ (j + 1) + 3).log2 ≤ j + 5 := by
    have hlt : 8 * 2 ^ (j + 1) + 3 < 2 ^ (j + 5) := by
      have e5 : 2 ^ (j + 5) = 16 * 2 ^ (j + 1) := by ring
      have hp : 0 < 2 ^ (j + 1) := by positivity
      rw [e5]
      omega
    exact ((Nat.log2_lt (by omega)).mpr hlt).le
  have hs := totV_shift_sum (j - 1092) 2184 ((8 * 2 ^ (j + 1) + 3).log2 - 2184)
  have e3 : j - 1092 - 2184 = j - 3276 := by omega
  rw [e3] at hs
  refine le_trans hs ?_
  omega

#print axioms three_pow_bits
#print axioms paid_shell_le

end CollatzConjecture.SymmetricShare
