import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard15

/-! OddPaidSource23P28 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P28

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P28_of_mod {q : ℕ}
    (hq : q % 32768 = 15785 ∨
      q % 32768 = 15790 ∨
      q % 32768 = 15884 ∨
      q % 32768 = 16110 ∨
      q % 32768 = 16217 ∨
      q % 32768 = 16298 ∨
      q % 32768 = 16397 ∨
      q % 32768 = 16525 ∨
      q % 32768 = 16797 ∨
      q % 32768 = 17177 ∨
      q % 32768 = 17249 ∨
      q % 32768 = 17379 ∨
      q % 32768 = 17523 ∨
      q % 32768 = 17886 ∨
      q % 32768 = 18889) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 15785 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_15785 k).1, (OddMeeting23Shard15.meet23_15785 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15790 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_15790 k).1, (OddMeeting23Shard15.meet23_15790 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15884 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_15884 k).1, (OddMeeting23Shard15.meet23_15884 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16110 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_16110 k).1, (OddMeeting23Shard15.meet23_16110 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16217 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_16217 k).1, (OddMeeting23Shard15.meet23_16217 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16298 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_16298 k).1, (OddMeeting23Shard15.meet23_16298 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16397 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_16397 k).1, (OddMeeting23Shard15.meet23_16397 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16525 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_16525 k).1, (OddMeeting23Shard15.meet23_16525 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16797 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_16797 k).1, (OddMeeting23Shard15.meet23_16797 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 17177 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_17177 k).1, (OddMeeting23Shard15.meet23_17177 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 17249 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_17249 k).1, (OddMeeting23Shard15.meet23_17249 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 17379 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_17379 k).1, (OddMeeting23Shard15.meet23_17379 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 17523 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_17523 k).1, (OddMeeting23Shard15.meet23_17523 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 17886 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_17886 k).1, (OddMeeting23Shard15.meet23_17886 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 18889 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard15.meet23_18889 k).1, (OddMeeting23Shard15.meet23_18889 k).2]⟩

theorem paid23P28_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 15785 ∨
      q % 32768 = 15790 ∨
      q % 32768 = 15884 ∨
      q % 32768 = 16110 ∨
      q % 32768 = 16217 ∨
      q % 32768 = 16298 ∨
      q % 32768 = 16397 ∨
      q % 32768 = 16525 ∨
      q % 32768 = 16797 ∨
      q % 32768 = 17177 ∨
      q % 32768 = 17249 ∨
      q % 32768 = 17379 ∨
      q % 32768 = 17523 ∨
      q % 32768 = 17886 ∨
      q % 32768 = 18889) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P28_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P28_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 15785 ∨
      q % 32768 = 15790 ∨
      q % 32768 = 15884 ∨
      q % 32768 = 16110 ∨
      q % 32768 = 16217 ∨
      q % 32768 = 16298 ∨
      q % 32768 = 16397 ∨
      q % 32768 = 16525 ∨
      q % 32768 = 16797 ∨
      q % 32768 = 17177 ∨
      q % 32768 = 17249 ∨
      q % 32768 = 17379 ∨
      q % 32768 = 17523 ∨
      q % 32768 = 17886 ∨
      q % 32768 = 18889) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P28_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P28
