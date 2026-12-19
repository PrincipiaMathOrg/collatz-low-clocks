import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard13

/-! OddPaidSource23P26 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P26

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P26_of_mod {q : ℕ}
    (hq : q % 32768 = 10979 ∨
      q % 32768 = 11323 ∨
      q % 32768 = 11358 ∨
      q % 32768 = 11387 ∨
      q % 32768 = 11605 ∨
      q % 32768 = 11633 ∨
      q % 32768 = 11749 ∨
      q % 32768 = 11797 ∨
      q % 32768 = 11981 ∨
      q % 32768 = 12382 ∨
      q % 32768 = 12446 ∨
      q % 32768 = 12850 ∨
      q % 32768 = 12862 ∨
      q % 32768 = 13118 ∨
      q % 32768 = 13227) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 10979 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_10979 k).1, (OddMeeting23Shard13.meet23_10979 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11323 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11323 k).1, (OddMeeting23Shard13.meet23_11323 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11358 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11358 k).1, (OddMeeting23Shard13.meet23_11358 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11387 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11387 k).1, (OddMeeting23Shard13.meet23_11387 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11605 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11605 k).1, (OddMeeting23Shard13.meet23_11605 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11633 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11633 k).1, (OddMeeting23Shard13.meet23_11633 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11749 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11749 k).1, (OddMeeting23Shard13.meet23_11749 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11797 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11797 k).1, (OddMeeting23Shard13.meet23_11797 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11981 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_11981 k).1, (OddMeeting23Shard13.meet23_11981 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12382 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_12382 k).1, (OddMeeting23Shard13.meet23_12382 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12446 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_12446 k).1, (OddMeeting23Shard13.meet23_12446 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12850 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_12850 k).1, (OddMeeting23Shard13.meet23_12850 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12862 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_12862 k).1, (OddMeeting23Shard13.meet23_12862 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13118 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_13118 k).1, (OddMeeting23Shard13.meet23_13118 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13227 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard13.meet23_13227 k).1, (OddMeeting23Shard13.meet23_13227 k).2]⟩

theorem paid23P26_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 10979 ∨
      q % 32768 = 11323 ∨
      q % 32768 = 11358 ∨
      q % 32768 = 11387 ∨
      q % 32768 = 11605 ∨
      q % 32768 = 11633 ∨
      q % 32768 = 11749 ∨
      q % 32768 = 11797 ∨
      q % 32768 = 11981 ∨
      q % 32768 = 12382 ∨
      q % 32768 = 12446 ∨
      q % 32768 = 12850 ∨
      q % 32768 = 12862 ∨
      q % 32768 = 13118 ∨
      q % 32768 = 13227) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P26_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P26_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 10979 ∨
      q % 32768 = 11323 ∨
      q % 32768 = 11358 ∨
      q % 32768 = 11387 ∨
      q % 32768 = 11605 ∨
      q % 32768 = 11633 ∨
      q % 32768 = 11749 ∨
      q % 32768 = 11797 ∨
      q % 32768 = 11981 ∨
      q % 32768 = 12382 ∨
      q % 32768 = 12446 ∨
      q % 32768 = 12850 ∨
      q % 32768 = 12862 ∨
      q % 32768 = 13118 ∨
      q % 32768 = 13227) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P26_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P26
