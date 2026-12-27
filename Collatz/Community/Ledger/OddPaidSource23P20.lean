import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard7

/-! OddPaidSource23P20 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P20

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P20_of_mod {q : ℕ}
    (hq : q % 32768 = 5789 ∨
      q % 32768 = 5913 ∨
      q % 32768 = 5971 ∨
      q % 32768 = 6601 ∨
      q % 32768 = 6766 ∨
      q % 32768 = 6814 ∨
      q % 32768 = 6846 ∨
      q % 32768 = 6894 ∨
      q % 32768 = 7105 ∨
      q % 32768 = 7537 ∨
      q % 32768 = 7581 ∨
      q % 32768 = 8286 ∨
      q % 32768 = 8350 ∨
      q % 32768 = 8761 ∨
      q % 32768 = 9022 ∨
      q % 32768 = 22173 ∨
      q % 32768 = 22297 ∨
      q % 32768 = 22355 ∨
      q % 32768 = 22985 ∨
      q % 32768 = 23150 ∨
      q % 32768 = 23198 ∨
      q % 32768 = 23230 ∨
      q % 32768 = 23278 ∨
      q % 32768 = 23489 ∨
      q % 32768 = 23921 ∨
      q % 32768 = 23965 ∨
      q % 32768 = 24670 ∨
      q % 32768 = 24734 ∨
      q % 32768 = 25145 ∨
      q % 32768 = 25406) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 5789 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_5789 k).1, (OddMeeting23Shard7.meet22_5789 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5913 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_5913 k).1, (OddMeeting23Shard7.meet22_5913 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5971 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_5971 k).1, (OddMeeting23Shard7.meet22_5971 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6601 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6601 k).1, (OddMeeting23Shard7.meet22_6601 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6766 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6766 k).1, (OddMeeting23Shard7.meet22_6766 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6814 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6814 k).1, (OddMeeting23Shard7.meet22_6814 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6846 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6846 k).1, (OddMeeting23Shard7.meet22_6846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6894 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6894 k).1, (OddMeeting23Shard7.meet22_6894 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7105 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_7105 k).1, (OddMeeting23Shard7.meet22_7105 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7537 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_7537 k).1, (OddMeeting23Shard7.meet22_7537 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7581 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_7581 k).1, (OddMeeting23Shard7.meet22_7581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8286 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_8286 k).1, (OddMeeting23Shard7.meet22_8286 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8350 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_8350 k).1, (OddMeeting23Shard7.meet22_8350 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8761 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_8761 k).1, (OddMeeting23Shard7.meet22_8761 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9022 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_9022 k).1, (OddMeeting23Shard7.meet22_9022 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5789 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_5789 k).1, (OddMeeting23Shard7.meet22_5789 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5913 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_5913 k).1, (OddMeeting23Shard7.meet22_5913 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5971 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_5971 k).1, (OddMeeting23Shard7.meet22_5971 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6601 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6601 k).1, (OddMeeting23Shard7.meet22_6601 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6766 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6766 k).1, (OddMeeting23Shard7.meet22_6766 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6814 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6814 k).1, (OddMeeting23Shard7.meet22_6814 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6846 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6846 k).1, (OddMeeting23Shard7.meet22_6846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6894 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_6894 k).1, (OddMeeting23Shard7.meet22_6894 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7105 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_7105 k).1, (OddMeeting23Shard7.meet22_7105 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7537 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_7537 k).1, (OddMeeting23Shard7.meet22_7537 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7581 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_7581 k).1, (OddMeeting23Shard7.meet22_7581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8286 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_8286 k).1, (OddMeeting23Shard7.meet22_8286 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8350 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_8350 k).1, (OddMeeting23Shard7.meet22_8350 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 8761 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_8761 k).1, (OddMeeting23Shard7.meet22_8761 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9022 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard7.meet22_9022 k).1, (OddMeeting23Shard7.meet22_9022 k).2]⟩

theorem paid23P20_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 5789 ∨
      q % 32768 = 5913 ∨
      q % 32768 = 5971 ∨
      q % 32768 = 6601 ∨
      q % 32768 = 6766 ∨
      q % 32768 = 6814 ∨
      q % 32768 = 6846 ∨
      q % 32768 = 6894 ∨
      q % 32768 = 7105 ∨
      q % 32768 = 7537 ∨
      q % 32768 = 7581 ∨
      q % 32768 = 8286 ∨
      q % 32768 = 8350 ∨
      q % 32768 = 8761 ∨
      q % 32768 = 9022 ∨
      q % 32768 = 22173 ∨
      q % 32768 = 22297 ∨
      q % 32768 = 22355 ∨
      q % 32768 = 22985 ∨
      q % 32768 = 23150 ∨
      q % 32768 = 23198 ∨
      q % 32768 = 23230 ∨
      q % 32768 = 23278 ∨
      q % 32768 = 23489 ∨
      q % 32768 = 23921 ∨
      q % 32768 = 23965 ∨
      q % 32768 = 24670 ∨
      q % 32768 = 24734 ∨
      q % 32768 = 25145 ∨
      q % 32768 = 25406) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P20_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P20_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 5789 ∨
      q % 32768 = 5913 ∨
      q % 32768 = 5971 ∨
      q % 32768 = 6601 ∨
      q % 32768 = 6766 ∨
      q % 32768 = 6814 ∨
      q % 32768 = 6846 ∨
      q % 32768 = 6894 ∨
      q % 32768 = 7105 ∨
      q % 32768 = 7537 ∨
      q % 32768 = 7581 ∨
      q % 32768 = 8286 ∨
      q % 32768 = 8350 ∨
      q % 32768 = 8761 ∨
      q % 32768 = 9022 ∨
      q % 32768 = 22173 ∨
      q % 32768 = 22297 ∨
      q % 32768 = 22355 ∨
      q % 32768 = 22985 ∨
      q % 32768 = 23150 ∨
      q % 32768 = 23198 ∨
      q % 32768 = 23230 ∨
      q % 32768 = 23278 ∨
      q % 32768 = 23489 ∨
      q % 32768 = 23921 ∨
      q % 32768 = 23965 ∨
      q % 32768 = 24670 ∨
      q % 32768 = 24734 ∨
      q % 32768 = 25145 ∨
      q % 32768 = 25406) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P20_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P20
