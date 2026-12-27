import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard18

/-! OddPaidSource23P31 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P31

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P31_of_mod {q : ℕ}
    (hq : q % 32768 = 24510 ∨
      q % 32768 = 25069 ∨
      q % 32768 = 25460 ∨
      q % 32768 = 25716 ∨
      q % 32768 = 25773 ∨
      q % 32768 = 25774 ∨
      q % 32768 = 26009 ∨
      q % 32768 = 26054 ∨
      q % 32768 = 26237 ∨
      q % 32768 = 26330 ∨
      q % 32768 = 26365 ∨
      q % 32768 = 26393 ∨
      q % 32768 = 26402 ∨
      q % 32768 = 26434 ∨
      q % 32768 = 26509) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 24510 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_24510 k).1, (OddMeeting23Shard18.meet23_24510 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 25069 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_25069 k).1, (OddMeeting23Shard18.meet23_25069 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 25460 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_25460 k).1, (OddMeeting23Shard18.meet23_25460 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 25716 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_25716 k).1, (OddMeeting23Shard18.meet23_25716 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 25773 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_25773 k).1, (OddMeeting23Shard18.meet23_25773 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 25774 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_25774 k).1, (OddMeeting23Shard18.meet23_25774 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26009 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26009 k).1, (OddMeeting23Shard18.meet23_26009 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26054 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26054 k).1, (OddMeeting23Shard18.meet23_26054 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26237 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26237 k).1, (OddMeeting23Shard18.meet23_26237 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26330 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26330 k).1, (OddMeeting23Shard18.meet23_26330 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26365 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26365 k).1, (OddMeeting23Shard18.meet23_26365 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26393 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26393 k).1, (OddMeeting23Shard18.meet23_26393 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26402 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26402 k).1, (OddMeeting23Shard18.meet23_26402 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26434 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26434 k).1, (OddMeeting23Shard18.meet23_26434 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 26509 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard18.meet23_26509 k).1, (OddMeeting23Shard18.meet23_26509 k).2]⟩

theorem paid23P31_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 24510 ∨
      q % 32768 = 25069 ∨
      q % 32768 = 25460 ∨
      q % 32768 = 25716 ∨
      q % 32768 = 25773 ∨
      q % 32768 = 25774 ∨
      q % 32768 = 26009 ∨
      q % 32768 = 26054 ∨
      q % 32768 = 26237 ∨
      q % 32768 = 26330 ∨
      q % 32768 = 26365 ∨
      q % 32768 = 26393 ∨
      q % 32768 = 26402 ∨
      q % 32768 = 26434 ∨
      q % 32768 = 26509) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P31_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P31_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 24510 ∨
      q % 32768 = 25069 ∨
      q % 32768 = 25460 ∨
      q % 32768 = 25716 ∨
      q % 32768 = 25773 ∨
      q % 32768 = 25774 ∨
      q % 32768 = 26009 ∨
      q % 32768 = 26054 ∨
      q % 32768 = 26237 ∨
      q % 32768 = 26330 ∨
      q % 32768 = 26365 ∨
      q % 32768 = 26393 ∨
      q % 32768 = 26402 ∨
      q % 32768 = 26434 ∨
      q % 32768 = 26509) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P31_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P31
