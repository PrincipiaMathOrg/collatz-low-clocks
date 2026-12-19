import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard5

/-! OddPaidSource23P18 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P18

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P18_of_mod {q : ℕ}
    (hq : q % 32768 = 119 ∨
      q % 32768 = 177 ∨
      q % 32768 = 222 ∨
      q % 32768 = 406 ∨
      q % 32768 = 657 ∨
      q % 32768 = 939 ∨
      q % 32768 = 1261 ∨
      q % 32768 = 1494 ∨
      q % 32768 = 1697 ∨
      q % 32768 = 1825 ∨
      q % 32768 = 1846 ∨
      q % 32768 = 2246 ∨
      q % 32768 = 2265 ∨
      q % 32768 = 2665 ∨
      q % 32768 = 3350 ∨
      q % 32768 = 16503 ∨
      q % 32768 = 16561 ∨
      q % 32768 = 16606 ∨
      q % 32768 = 16790 ∨
      q % 32768 = 17041 ∨
      q % 32768 = 17323 ∨
      q % 32768 = 17645 ∨
      q % 32768 = 17878 ∨
      q % 32768 = 18081 ∨
      q % 32768 = 18209 ∨
      q % 32768 = 18230 ∨
      q % 32768 = 18630 ∨
      q % 32768 = 18649 ∨
      q % 32768 = 19049 ∨
      q % 32768 = 19734) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 119 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_119 k).1, (OddMeeting23Shard5.meet22_119 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 177 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_177 k).1, (OddMeeting23Shard5.meet22_177 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 222 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_222 k).1, (OddMeeting23Shard5.meet22_222 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 406 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_406 k).1, (OddMeeting23Shard5.meet22_406 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 657 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_657 k).1, (OddMeeting23Shard5.meet22_657 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 939 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_939 k).1, (OddMeeting23Shard5.meet22_939 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1261 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1261 k).1, (OddMeeting23Shard5.meet22_1261 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1494 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1494 k).1, (OddMeeting23Shard5.meet22_1494 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1697 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1697 k).1, (OddMeeting23Shard5.meet22_1697 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1825 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1825 k).1, (OddMeeting23Shard5.meet22_1825 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1846 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1846 k).1, (OddMeeting23Shard5.meet22_1846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2246 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_2246 k).1, (OddMeeting23Shard5.meet22_2246 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2265 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_2265 k).1, (OddMeeting23Shard5.meet22_2265 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2665 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_2665 k).1, (OddMeeting23Shard5.meet22_2665 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3350 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_3350 k).1, (OddMeeting23Shard5.meet22_3350 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 119 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_119 k).1, (OddMeeting23Shard5.meet22_119 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 177 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_177 k).1, (OddMeeting23Shard5.meet22_177 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 222 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_222 k).1, (OddMeeting23Shard5.meet22_222 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 406 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_406 k).1, (OddMeeting23Shard5.meet22_406 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 657 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_657 k).1, (OddMeeting23Shard5.meet22_657 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 939 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_939 k).1, (OddMeeting23Shard5.meet22_939 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1261 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1261 k).1, (OddMeeting23Shard5.meet22_1261 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1494 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1494 k).1, (OddMeeting23Shard5.meet22_1494 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1697 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1697 k).1, (OddMeeting23Shard5.meet22_1697 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1825 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1825 k).1, (OddMeeting23Shard5.meet22_1825 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1846 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_1846 k).1, (OddMeeting23Shard5.meet22_1846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2246 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_2246 k).1, (OddMeeting23Shard5.meet22_2246 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2265 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_2265 k).1, (OddMeeting23Shard5.meet22_2265 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2665 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_2665 k).1, (OddMeeting23Shard5.meet22_2665 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3350 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard5.meet22_3350 k).1, (OddMeeting23Shard5.meet22_3350 k).2]⟩

theorem paid23P18_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 119 ∨
      q % 32768 = 177 ∨
      q % 32768 = 222 ∨
      q % 32768 = 406 ∨
      q % 32768 = 657 ∨
      q % 32768 = 939 ∨
      q % 32768 = 1261 ∨
      q % 32768 = 1494 ∨
      q % 32768 = 1697 ∨
      q % 32768 = 1825 ∨
      q % 32768 = 1846 ∨
      q % 32768 = 2246 ∨
      q % 32768 = 2265 ∨
      q % 32768 = 2665 ∨
      q % 32768 = 3350 ∨
      q % 32768 = 16503 ∨
      q % 32768 = 16561 ∨
      q % 32768 = 16606 ∨
      q % 32768 = 16790 ∨
      q % 32768 = 17041 ∨
      q % 32768 = 17323 ∨
      q % 32768 = 17645 ∨
      q % 32768 = 17878 ∨
      q % 32768 = 18081 ∨
      q % 32768 = 18209 ∨
      q % 32768 = 18230 ∨
      q % 32768 = 18630 ∨
      q % 32768 = 18649 ∨
      q % 32768 = 19049 ∨
      q % 32768 = 19734) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P18_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P18_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 119 ∨
      q % 32768 = 177 ∨
      q % 32768 = 222 ∨
      q % 32768 = 406 ∨
      q % 32768 = 657 ∨
      q % 32768 = 939 ∨
      q % 32768 = 1261 ∨
      q % 32768 = 1494 ∨
      q % 32768 = 1697 ∨
      q % 32768 = 1825 ∨
      q % 32768 = 1846 ∨
      q % 32768 = 2246 ∨
      q % 32768 = 2265 ∨
      q % 32768 = 2665 ∨
      q % 32768 = 3350 ∨
      q % 32768 = 16503 ∨
      q % 32768 = 16561 ∨
      q % 32768 = 16606 ∨
      q % 32768 = 16790 ∨
      q % 32768 = 17041 ∨
      q % 32768 = 17323 ∨
      q % 32768 = 17645 ∨
      q % 32768 = 17878 ∨
      q % 32768 = 18081 ∨
      q % 32768 = 18209 ∨
      q % 32768 = 18230 ∨
      q % 32768 = 18630 ∨
      q % 32768 = 18649 ∨
      q % 32768 = 19049 ∨
      q % 32768 = 19734) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P18_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P18
