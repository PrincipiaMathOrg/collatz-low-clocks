import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard12

/-! OddPaidSource23P25 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P25

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P25_of_mod {q : ℕ}
    (hq : q % 32768 = 7433 ∨
      q % 32768 = 8201 ∨
      q % 32768 = 8240 ∨
      q % 32768 = 8524 ∨
      q % 32768 = 8533 ∨
      q % 32768 = 8730 ∨
      q % 32768 = 8817 ∨
      q % 32768 = 9214 ∨
      q % 32768 = 9486 ∨
      q % 32768 = 9769 ∨
      q % 32768 = 9774 ∨
      q % 32768 = 9789 ∨
      q % 32768 = 9885 ∨
      q % 32768 = 10067 ∨
      q % 32768 = 10306) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 7433 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_7433 k).1, (OddMeeting23Shard12.meet23_7433 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8201 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_8201 k).1, (OddMeeting23Shard12.meet23_8201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8240 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_8240 k).1, (OddMeeting23Shard12.meet23_8240 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8524 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_8524 k).1, (OddMeeting23Shard12.meet23_8524 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8533 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_8533 k).1, (OddMeeting23Shard12.meet23_8533 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8730 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_8730 k).1, (OddMeeting23Shard12.meet23_8730 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8817 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_8817 k).1, (OddMeeting23Shard12.meet23_8817 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9214 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_9214 k).1, (OddMeeting23Shard12.meet23_9214 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9486 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_9486 k).1, (OddMeeting23Shard12.meet23_9486 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9769 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_9769 k).1, (OddMeeting23Shard12.meet23_9769 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9774 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_9774 k).1, (OddMeeting23Shard12.meet23_9774 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9789 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_9789 k).1, (OddMeeting23Shard12.meet23_9789 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9885 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_9885 k).1, (OddMeeting23Shard12.meet23_9885 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10067 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_10067 k).1, (OddMeeting23Shard12.meet23_10067 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10306 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard12.meet23_10306 k).1, (OddMeeting23Shard12.meet23_10306 k).2]⟩

theorem paid23P25_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 7433 ∨
      q % 32768 = 8201 ∨
      q % 32768 = 8240 ∨
      q % 32768 = 8524 ∨
      q % 32768 = 8533 ∨
      q % 32768 = 8730 ∨
      q % 32768 = 8817 ∨
      q % 32768 = 9214 ∨
      q % 32768 = 9486 ∨
      q % 32768 = 9769 ∨
      q % 32768 = 9774 ∨
      q % 32768 = 9789 ∨
      q % 32768 = 9885 ∨
      q % 32768 = 10067 ∨
      q % 32768 = 10306) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P25_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P25_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 7433 ∨
      q % 32768 = 8201 ∨
      q % 32768 = 8240 ∨
      q % 32768 = 8524 ∨
      q % 32768 = 8533 ∨
      q % 32768 = 8730 ∨
      q % 32768 = 8817 ∨
      q % 32768 = 9214 ∨
      q % 32768 = 9486 ∨
      q % 32768 = 9769 ∨
      q % 32768 = 9774 ∨
      q % 32768 = 9789 ∨
      q % 32768 = 9885 ∨
      q % 32768 = 10067 ∨
      q % 32768 = 10306) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P25_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P25
