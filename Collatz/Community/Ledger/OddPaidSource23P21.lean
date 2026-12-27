import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard8

/-! OddPaidSource23P21 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P21

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P21_of_mod {q : ℕ}
    (hq : q % 32768 = 9203 ∨
      q % 32768 = 9305 ∨
      q % 32768 = 9910 ∨
      q % 32768 = 10062 ∨
      q % 32768 = 10281 ∨
      q % 32768 = 10545 ∨
      q % 32768 = 10589 ∨
      q % 32768 = 10701 ∨
      q % 32768 = 11285 ∨
      q % 32768 = 11334 ∨
      q % 32768 = 11386 ∨
      q % 32768 = 11510 ∨
      q % 32768 = 11598 ∨
      q % 32768 = 11689 ∨
      q % 32768 = 11694 ∨
      q % 32768 = 25587 ∨
      q % 32768 = 25689 ∨
      q % 32768 = 26294 ∨
      q % 32768 = 26446 ∨
      q % 32768 = 26665 ∨
      q % 32768 = 26929 ∨
      q % 32768 = 26973 ∨
      q % 32768 = 27085 ∨
      q % 32768 = 27669 ∨
      q % 32768 = 27718 ∨
      q % 32768 = 27770 ∨
      q % 32768 = 27894 ∨
      q % 32768 = 27982 ∨
      q % 32768 = 28073 ∨
      q % 32768 = 28078) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 9203 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_9203 k).1, (OddMeeting23Shard8.meet22_9203 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9305 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_9305 k).1, (OddMeeting23Shard8.meet22_9305 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9910 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_9910 k).1, (OddMeeting23Shard8.meet22_9910 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10062 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10062 k).1, (OddMeeting23Shard8.meet22_10062 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10281 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10281 k).1, (OddMeeting23Shard8.meet22_10281 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10545 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10545 k).1, (OddMeeting23Shard8.meet22_10545 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10589 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10589 k).1, (OddMeeting23Shard8.meet22_10589 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10701 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10701 k).1, (OddMeeting23Shard8.meet22_10701 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11285 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11285 k).1, (OddMeeting23Shard8.meet22_11285 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11334 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11334 k).1, (OddMeeting23Shard8.meet22_11334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11386 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11386 k).1, (OddMeeting23Shard8.meet22_11386 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11510 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11510 k).1, (OddMeeting23Shard8.meet22_11510 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11598 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11598 k).1, (OddMeeting23Shard8.meet22_11598 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11689 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11689 k).1, (OddMeeting23Shard8.meet22_11689 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11694 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11694 k).1, (OddMeeting23Shard8.meet22_11694 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9203 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_9203 k).1, (OddMeeting23Shard8.meet22_9203 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9305 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_9305 k).1, (OddMeeting23Shard8.meet22_9305 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 9910 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_9910 k).1, (OddMeeting23Shard8.meet22_9910 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10062 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10062 k).1, (OddMeeting23Shard8.meet22_10062 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10281 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10281 k).1, (OddMeeting23Shard8.meet22_10281 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10545 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10545 k).1, (OddMeeting23Shard8.meet22_10545 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10589 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10589 k).1, (OddMeeting23Shard8.meet22_10589 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 10701 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_10701 k).1, (OddMeeting23Shard8.meet22_10701 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11285 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11285 k).1, (OddMeeting23Shard8.meet22_11285 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11334 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11334 k).1, (OddMeeting23Shard8.meet22_11334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11386 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11386 k).1, (OddMeeting23Shard8.meet22_11386 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11510 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11510 k).1, (OddMeeting23Shard8.meet22_11510 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11598 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11598 k).1, (OddMeeting23Shard8.meet22_11598 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11689 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11689 k).1, (OddMeeting23Shard8.meet22_11689 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 11694 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard8.meet22_11694 k).1, (OddMeeting23Shard8.meet22_11694 k).2]⟩

theorem paid23P21_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 9203 ∨
      q % 32768 = 9305 ∨
      q % 32768 = 9910 ∨
      q % 32768 = 10062 ∨
      q % 32768 = 10281 ∨
      q % 32768 = 10545 ∨
      q % 32768 = 10589 ∨
      q % 32768 = 10701 ∨
      q % 32768 = 11285 ∨
      q % 32768 = 11334 ∨
      q % 32768 = 11386 ∨
      q % 32768 = 11510 ∨
      q % 32768 = 11598 ∨
      q % 32768 = 11689 ∨
      q % 32768 = 11694 ∨
      q % 32768 = 25587 ∨
      q % 32768 = 25689 ∨
      q % 32768 = 26294 ∨
      q % 32768 = 26446 ∨
      q % 32768 = 26665 ∨
      q % 32768 = 26929 ∨
      q % 32768 = 26973 ∨
      q % 32768 = 27085 ∨
      q % 32768 = 27669 ∨
      q % 32768 = 27718 ∨
      q % 32768 = 27770 ∨
      q % 32768 = 27894 ∨
      q % 32768 = 27982 ∨
      q % 32768 = 28073 ∨
      q % 32768 = 28078) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P21_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P21_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 9203 ∨
      q % 32768 = 9305 ∨
      q % 32768 = 9910 ∨
      q % 32768 = 10062 ∨
      q % 32768 = 10281 ∨
      q % 32768 = 10545 ∨
      q % 32768 = 10589 ∨
      q % 32768 = 10701 ∨
      q % 32768 = 11285 ∨
      q % 32768 = 11334 ∨
      q % 32768 = 11386 ∨
      q % 32768 = 11510 ∨
      q % 32768 = 11598 ∨
      q % 32768 = 11689 ∨
      q % 32768 = 11694 ∨
      q % 32768 = 25587 ∨
      q % 32768 = 25689 ∨
      q % 32768 = 26294 ∨
      q % 32768 = 26446 ∨
      q % 32768 = 26665 ∨
      q % 32768 = 26929 ∨
      q % 32768 = 26973 ∨
      q % 32768 = 27085 ∨
      q % 32768 = 27669 ∨
      q % 32768 = 27718 ∨
      q % 32768 = 27770 ∨
      q % 32768 = 27894 ∨
      q % 32768 = 27982 ∨
      q % 32768 = 28073 ∨
      q % 32768 = 28078) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P21_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P21
