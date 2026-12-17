import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard4

/-! OddPaidSource23P17 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P17

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P17_of_mod {q : ℕ}
    (hq : q % 32768 = 33 ∨
      q % 32768 = 4913 ∨
      q % 32768 = 5398 ∨
      q % 32768 = 5454 ∨
      q % 32768 = 5461 ∨
      q % 32768 = 5533 ∨
      q % 32768 = 5545 ∨
      q % 32768 = 5550 ∨
      q % 32768 = 5653 ∨
      q % 32768 = 6093 ∨
      q % 32768 = 7283 ∨
      q % 32768 = 7741 ∨
      q % 32768 = 7837 ∨
      q % 32768 = 7961 ∨
      q % 32768 = 7969 ∨
      q % 32768 = 13105 ∨
      q % 32768 = 13590 ∨
      q % 32768 = 13646 ∨
      q % 32768 = 13653 ∨
      q % 32768 = 13725 ∨
      q % 32768 = 13737 ∨
      q % 32768 = 13742 ∨
      q % 32768 = 13845 ∨
      q % 32768 = 14285 ∨
      q % 32768 = 15475 ∨
      q % 32768 = 15933 ∨
      q % 32768 = 16029 ∨
      q % 32768 = 16153 ∨
      q % 32768 = 16161 ∨
      q % 32768 = 16417 ∨
      q % 32768 = 21297 ∨
      q % 32768 = 21782 ∨
      q % 32768 = 21838 ∨
      q % 32768 = 21845 ∨
      q % 32768 = 21917 ∨
      q % 32768 = 21929 ∨
      q % 32768 = 21934 ∨
      q % 32768 = 22037 ∨
      q % 32768 = 22477 ∨
      q % 32768 = 23667 ∨
      q % 32768 = 24125 ∨
      q % 32768 = 24221 ∨
      q % 32768 = 24345 ∨
      q % 32768 = 24353 ∨
      q % 32768 = 29489 ∨
      q % 32768 = 29974 ∨
      q % 32768 = 30030 ∨
      q % 32768 = 30037 ∨
      q % 32768 = 30109 ∨
      q % 32768 = 30121 ∨
      q % 32768 = 30126 ∨
      q % 32768 = 30229 ∨
      q % 32768 = 30669 ∨
      q % 32768 = 31859 ∨
      q % 32768 = 32317 ∨
      q % 32768 = 32413 ∨
      q % 32768 = 32537 ∨
      q % 32768 = 32545) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 33 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard4.meet22_33 k).1, (OddMeeting23Shard4.meet22_33 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4913 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_4913 k).1, (OddMeeting23Shard4.meet21_4913 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5398 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5398 k).1, (OddMeeting23Shard4.meet21_5398 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5454 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5454 k).1, (OddMeeting23Shard4.meet21_5454 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5461 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5461 k).1, (OddMeeting23Shard4.meet21_5461 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5533 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5533 k).1, (OddMeeting23Shard4.meet21_5533 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5545 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5545 k).1, (OddMeeting23Shard4.meet21_5545 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5550 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5550 k).1, (OddMeeting23Shard4.meet21_5550 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5653 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5653 k).1, (OddMeeting23Shard4.meet21_5653 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6093 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_6093 k).1, (OddMeeting23Shard4.meet21_6093 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7283 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7283 k).1, (OddMeeting23Shard4.meet21_7283 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7741 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7741 k).1, (OddMeeting23Shard4.meet21_7741 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7837 k).1, (OddMeeting23Shard4.meet21_7837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7961 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7961 k).1, (OddMeeting23Shard4.meet21_7961 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7969 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7969 k).1, (OddMeeting23Shard4.meet21_7969 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4913 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_4913 k).1, (OddMeeting23Shard4.meet21_4913 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5398 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5398 k).1, (OddMeeting23Shard4.meet21_5398 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5454 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5454 k).1, (OddMeeting23Shard4.meet21_5454 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5461 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5461 k).1, (OddMeeting23Shard4.meet21_5461 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5533 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5533 k).1, (OddMeeting23Shard4.meet21_5533 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5545 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5545 k).1, (OddMeeting23Shard4.meet21_5545 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5550 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5550 k).1, (OddMeeting23Shard4.meet21_5550 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5653 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5653 k).1, (OddMeeting23Shard4.meet21_5653 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6093 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_6093 k).1, (OddMeeting23Shard4.meet21_6093 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7283 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7283 k).1, (OddMeeting23Shard4.meet21_7283 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7741 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7741 k).1, (OddMeeting23Shard4.meet21_7741 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7837 k).1, (OddMeeting23Shard4.meet21_7837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7961 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7961 k).1, (OddMeeting23Shard4.meet21_7961 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7969 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7969 k).1, (OddMeeting23Shard4.meet21_7969 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 33 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard4.meet22_33 k).1, (OddMeeting23Shard4.meet22_33 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4913 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_4913 k).1, (OddMeeting23Shard4.meet21_4913 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5398 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5398 k).1, (OddMeeting23Shard4.meet21_5398 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5454 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5454 k).1, (OddMeeting23Shard4.meet21_5454 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5461 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5461 k).1, (OddMeeting23Shard4.meet21_5461 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5533 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5533 k).1, (OddMeeting23Shard4.meet21_5533 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5545 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5545 k).1, (OddMeeting23Shard4.meet21_5545 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5550 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5550 k).1, (OddMeeting23Shard4.meet21_5550 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5653 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5653 k).1, (OddMeeting23Shard4.meet21_5653 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6093 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_6093 k).1, (OddMeeting23Shard4.meet21_6093 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7283 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7283 k).1, (OddMeeting23Shard4.meet21_7283 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7741 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7741 k).1, (OddMeeting23Shard4.meet21_7741 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7837 k).1, (OddMeeting23Shard4.meet21_7837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7961 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7961 k).1, (OddMeeting23Shard4.meet21_7961 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7969 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7969 k).1, (OddMeeting23Shard4.meet21_7969 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4913 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_4913 k).1, (OddMeeting23Shard4.meet21_4913 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5398 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5398 k).1, (OddMeeting23Shard4.meet21_5398 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5454 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5454 k).1, (OddMeeting23Shard4.meet21_5454 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5461 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5461 k).1, (OddMeeting23Shard4.meet21_5461 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5533 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5533 k).1, (OddMeeting23Shard4.meet21_5533 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5545 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5545 k).1, (OddMeeting23Shard4.meet21_5545 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5550 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5550 k).1, (OddMeeting23Shard4.meet21_5550 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5653 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_5653 k).1, (OddMeeting23Shard4.meet21_5653 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 6093 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_6093 k).1, (OddMeeting23Shard4.meet21_6093 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7283 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7283 k).1, (OddMeeting23Shard4.meet21_7283 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7741 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7741 k).1, (OddMeeting23Shard4.meet21_7741 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7837 k).1, (OddMeeting23Shard4.meet21_7837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7961 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7961 k).1, (OddMeeting23Shard4.meet21_7961 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 7969 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard4.meet21_7969 k).1, (OddMeeting23Shard4.meet21_7969 k).2]⟩

theorem paid23P17_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 33 ∨
      q % 32768 = 4913 ∨
      q % 32768 = 5398 ∨
      q % 32768 = 5454 ∨
      q % 32768 = 5461 ∨
      q % 32768 = 5533 ∨
      q % 32768 = 5545 ∨
      q % 32768 = 5550 ∨
      q % 32768 = 5653 ∨
      q % 32768 = 6093 ∨
      q % 32768 = 7283 ∨
      q % 32768 = 7741 ∨
      q % 32768 = 7837 ∨
      q % 32768 = 7961 ∨
      q % 32768 = 7969 ∨
      q % 32768 = 13105 ∨
      q % 32768 = 13590 ∨
      q % 32768 = 13646 ∨
      q % 32768 = 13653 ∨
      q % 32768 = 13725 ∨
      q % 32768 = 13737 ∨
      q % 32768 = 13742 ∨
      q % 32768 = 13845 ∨
      q % 32768 = 14285 ∨
      q % 32768 = 15475 ∨
      q % 32768 = 15933 ∨
      q % 32768 = 16029 ∨
      q % 32768 = 16153 ∨
      q % 32768 = 16161 ∨
      q % 32768 = 16417 ∨
      q % 32768 = 21297 ∨
      q % 32768 = 21782 ∨
      q % 32768 = 21838 ∨
      q % 32768 = 21845 ∨
      q % 32768 = 21917 ∨
      q % 32768 = 21929 ∨
      q % 32768 = 21934 ∨
      q % 32768 = 22037 ∨
      q % 32768 = 22477 ∨
      q % 32768 = 23667 ∨
      q % 32768 = 24125 ∨
      q % 32768 = 24221 ∨
      q % 32768 = 24345 ∨
      q % 32768 = 24353 ∨
      q % 32768 = 29489 ∨
      q % 32768 = 29974 ∨
      q % 32768 = 30030 ∨
      q % 32768 = 30037 ∨
      q % 32768 = 30109 ∨
      q % 32768 = 30121 ∨
      q % 32768 = 30126 ∨
      q % 32768 = 30229 ∨
      q % 32768 = 30669 ∨
      q % 32768 = 31859 ∨
      q % 32768 = 32317 ∨
      q % 32768 = 32413 ∨
      q % 32768 = 32537 ∨
      q % 32768 = 32545) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P17_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P17_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 33 ∨
      q % 32768 = 4913 ∨
      q % 32768 = 5398 ∨
      q % 32768 = 5454 ∨
      q % 32768 = 5461 ∨
      q % 32768 = 5533 ∨
      q % 32768 = 5545 ∨
      q % 32768 = 5550 ∨
      q % 32768 = 5653 ∨
      q % 32768 = 6093 ∨
      q % 32768 = 7283 ∨
      q % 32768 = 7741 ∨
      q % 32768 = 7837 ∨
      q % 32768 = 7961 ∨
      q % 32768 = 7969 ∨
      q % 32768 = 13105 ∨
      q % 32768 = 13590 ∨
      q % 32768 = 13646 ∨
      q % 32768 = 13653 ∨
      q % 32768 = 13725 ∨
      q % 32768 = 13737 ∨
      q % 32768 = 13742 ∨
      q % 32768 = 13845 ∨
      q % 32768 = 14285 ∨
      q % 32768 = 15475 ∨
      q % 32768 = 15933 ∨
      q % 32768 = 16029 ∨
      q % 32768 = 16153 ∨
      q % 32768 = 16161 ∨
      q % 32768 = 16417 ∨
      q % 32768 = 21297 ∨
      q % 32768 = 21782 ∨
      q % 32768 = 21838 ∨
      q % 32768 = 21845 ∨
      q % 32768 = 21917 ∨
      q % 32768 = 21929 ∨
      q % 32768 = 21934 ∨
      q % 32768 = 22037 ∨
      q % 32768 = 22477 ∨
      q % 32768 = 23667 ∨
      q % 32768 = 24125 ∨
      q % 32768 = 24221 ∨
      q % 32768 = 24345 ∨
      q % 32768 = 24353 ∨
      q % 32768 = 29489 ∨
      q % 32768 = 29974 ∨
      q % 32768 = 30030 ∨
      q % 32768 = 30037 ∨
      q % 32768 = 30109 ∨
      q % 32768 = 30121 ∨
      q % 32768 = 30126 ∨
      q % 32768 = 30229 ∨
      q % 32768 = 30669 ∨
      q % 32768 = 31859 ∨
      q % 32768 = 32317 ∨
      q % 32768 = 32413 ∨
      q % 32768 = 32537 ∨
      q % 32768 = 32545) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P17_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P17
