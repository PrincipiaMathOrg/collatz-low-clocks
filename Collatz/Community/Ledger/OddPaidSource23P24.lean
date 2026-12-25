import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard11

/-! OddPaidSource23P24 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P24

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P24_of_mod {q : ℕ}
    (hq : q % 32768 = 3126 ∨
      q % 32768 = 3581 ∨
      q % 32768 = 3869 ∨
      q % 32768 = 3897 ∨
      q % 32768 = 4185 ∨
      q % 32768 = 4273 ∨
      q % 32768 = 4665 ∨
      q % 32768 = 4753 ∨
      q % 32768 = 5590 ∨
      q % 32768 = 5867 ∨
      q % 32768 = 5966 ∨
      q % 32768 = 6185 ∨
      q % 32768 = 6406 ∨
      q % 32768 = 6493 ∨
      q % 32768 = 7414) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 3126 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_3126 k).1, (OddMeeting23Shard11.meet23_3126 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3581 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_3581 k).1, (OddMeeting23Shard11.meet23_3581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3869 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_3869 k).1, (OddMeeting23Shard11.meet23_3869 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3897 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_3897 k).1, (OddMeeting23Shard11.meet23_3897 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4185 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_4185 k).1, (OddMeeting23Shard11.meet23_4185 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4273 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_4273 k).1, (OddMeeting23Shard11.meet23_4273 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4665 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_4665 k).1, (OddMeeting23Shard11.meet23_4665 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4753 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_4753 k).1, (OddMeeting23Shard11.meet23_4753 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5590 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_5590 k).1, (OddMeeting23Shard11.meet23_5590 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5867 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_5867 k).1, (OddMeeting23Shard11.meet23_5867 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5966 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_5966 k).1, (OddMeeting23Shard11.meet23_5966 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6185 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_6185 k).1, (OddMeeting23Shard11.meet23_6185 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6406 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_6406 k).1, (OddMeeting23Shard11.meet23_6406 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6493 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_6493 k).1, (OddMeeting23Shard11.meet23_6493 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7414 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard11.meet23_7414 k).1, (OddMeeting23Shard11.meet23_7414 k).2]⟩

theorem paid23P24_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 3126 ∨
      q % 32768 = 3581 ∨
      q % 32768 = 3869 ∨
      q % 32768 = 3897 ∨
      q % 32768 = 4185 ∨
      q % 32768 = 4273 ∨
      q % 32768 = 4665 ∨
      q % 32768 = 4753 ∨
      q % 32768 = 5590 ∨
      q % 32768 = 5867 ∨
      q % 32768 = 5966 ∨
      q % 32768 = 6185 ∨
      q % 32768 = 6406 ∨
      q % 32768 = 6493 ∨
      q % 32768 = 7414) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P24_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P24_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 3126 ∨
      q % 32768 = 3581 ∨
      q % 32768 = 3869 ∨
      q % 32768 = 3897 ∨
      q % 32768 = 4185 ∨
      q % 32768 = 4273 ∨
      q % 32768 = 4665 ∨
      q % 32768 = 4753 ∨
      q % 32768 = 5590 ∨
      q % 32768 = 5867 ∨
      q % 32768 = 5966 ∨
      q % 32768 = 6185 ∨
      q % 32768 = 6406 ∨
      q % 32768 = 6493 ∨
      q % 32768 = 7414) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P24_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P24
