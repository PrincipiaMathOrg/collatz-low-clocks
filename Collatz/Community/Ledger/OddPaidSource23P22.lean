import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard9

/-! OddPaidSource23P22 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P22

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P22_of_mod {q : ℕ}
    (hq : q % 32768 = 12237 ∨
      q % 32768 = 12297 ∨
      q % 32768 = 13427 ∨
      q % 32768 = 13486 ∨
      q % 32768 = 13949 ∨
      q % 32768 = 14077 ∨
      q % 32768 = 14114 ∨
      q % 32768 = 14146 ∨
      q % 32768 = 14485 ∨
      q % 32768 = 15066 ∨
      q % 32768 = 15153 ∨
      q % 32768 = 15350 ∨
      q % 32768 = 15589 ∨
      q % 32768 = 15701 ∨
      q % 32768 = 15715 ∨
      q % 32768 = 28621 ∨
      q % 32768 = 28681 ∨
      q % 32768 = 29811 ∨
      q % 32768 = 29870 ∨
      q % 32768 = 30333 ∨
      q % 32768 = 30461 ∨
      q % 32768 = 30498 ∨
      q % 32768 = 30530 ∨
      q % 32768 = 30869 ∨
      q % 32768 = 31450 ∨
      q % 32768 = 31537 ∨
      q % 32768 = 31734 ∨
      q % 32768 = 31973 ∨
      q % 32768 = 32085 ∨
      q % 32768 = 32099) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 12237 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_12237 k).1, (OddMeeting23Shard9.meet22_12237 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12297 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_12297 k).1, (OddMeeting23Shard9.meet22_12297 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13427 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_13427 k).1, (OddMeeting23Shard9.meet22_13427 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13486 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_13486 k).1, (OddMeeting23Shard9.meet22_13486 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13949 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_13949 k).1, (OddMeeting23Shard9.meet22_13949 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14077 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14077 k).1, (OddMeeting23Shard9.meet22_14077 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14114 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14114 k).1, (OddMeeting23Shard9.meet22_14114 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14146 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14146 k).1, (OddMeeting23Shard9.meet22_14146 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14485 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14485 k).1, (OddMeeting23Shard9.meet22_14485 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15066 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15066 k).1, (OddMeeting23Shard9.meet22_15066 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15153 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15153 k).1, (OddMeeting23Shard9.meet22_15153 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15350 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15350 k).1, (OddMeeting23Shard9.meet22_15350 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15589 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15589 k).1, (OddMeeting23Shard9.meet22_15589 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15701 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15701 k).1, (OddMeeting23Shard9.meet22_15701 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15715 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15715 k).1, (OddMeeting23Shard9.meet22_15715 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12237 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_12237 k).1, (OddMeeting23Shard9.meet22_12237 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 12297 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_12297 k).1, (OddMeeting23Shard9.meet22_12297 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13427 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_13427 k).1, (OddMeeting23Shard9.meet22_13427 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13486 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_13486 k).1, (OddMeeting23Shard9.meet22_13486 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13949 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_13949 k).1, (OddMeeting23Shard9.meet22_13949 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14077 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14077 k).1, (OddMeeting23Shard9.meet22_14077 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14114 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14114 k).1, (OddMeeting23Shard9.meet22_14114 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14146 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14146 k).1, (OddMeeting23Shard9.meet22_14146 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14485 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_14485 k).1, (OddMeeting23Shard9.meet22_14485 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15066 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15066 k).1, (OddMeeting23Shard9.meet22_15066 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15153 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15153 k).1, (OddMeeting23Shard9.meet22_15153 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15350 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15350 k).1, (OddMeeting23Shard9.meet22_15350 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15589 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15589 k).1, (OddMeeting23Shard9.meet22_15589 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15701 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15701 k).1, (OddMeeting23Shard9.meet22_15701 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15715 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard9.meet22_15715 k).1, (OddMeeting23Shard9.meet22_15715 k).2]⟩

theorem paid23P22_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 12237 ∨
      q % 32768 = 12297 ∨
      q % 32768 = 13427 ∨
      q % 32768 = 13486 ∨
      q % 32768 = 13949 ∨
      q % 32768 = 14077 ∨
      q % 32768 = 14114 ∨
      q % 32768 = 14146 ∨
      q % 32768 = 14485 ∨
      q % 32768 = 15066 ∨
      q % 32768 = 15153 ∨
      q % 32768 = 15350 ∨
      q % 32768 = 15589 ∨
      q % 32768 = 15701 ∨
      q % 32768 = 15715 ∨
      q % 32768 = 28621 ∨
      q % 32768 = 28681 ∨
      q % 32768 = 29811 ∨
      q % 32768 = 29870 ∨
      q % 32768 = 30333 ∨
      q % 32768 = 30461 ∨
      q % 32768 = 30498 ∨
      q % 32768 = 30530 ∨
      q % 32768 = 30869 ∨
      q % 32768 = 31450 ∨
      q % 32768 = 31537 ∨
      q % 32768 = 31734 ∨
      q % 32768 = 31973 ∨
      q % 32768 = 32085 ∨
      q % 32768 = 32099) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P22_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P22_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 12237 ∨
      q % 32768 = 12297 ∨
      q % 32768 = 13427 ∨
      q % 32768 = 13486 ∨
      q % 32768 = 13949 ∨
      q % 32768 = 14077 ∨
      q % 32768 = 14114 ∨
      q % 32768 = 14146 ∨
      q % 32768 = 14485 ∨
      q % 32768 = 15066 ∨
      q % 32768 = 15153 ∨
      q % 32768 = 15350 ∨
      q % 32768 = 15589 ∨
      q % 32768 = 15701 ∨
      q % 32768 = 15715 ∨
      q % 32768 = 28621 ∨
      q % 32768 = 28681 ∨
      q % 32768 = 29811 ∨
      q % 32768 = 29870 ∨
      q % 32768 = 30333 ∨
      q % 32768 = 30461 ∨
      q % 32768 = 30498 ∨
      q % 32768 = 30530 ∨
      q % 32768 = 30869 ∨
      q % 32768 = 31450 ∨
      q % 32768 = 31537 ∨
      q % 32768 = 31734 ∨
      q % 32768 = 31973 ∨
      q % 32768 = 32085 ∨
      q % 32768 = 32099) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P22_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P22
