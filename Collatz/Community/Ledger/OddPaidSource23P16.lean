import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard3

/-! OddPaidSource23P16 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P16

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P16_of_mod {q : ℕ}
    (hq : q % 32768 = 2142 ∨
      q % 32768 = 2189 ∨
      q % 32768 = 2206 ∨
      q % 32768 = 2225 ∨
      q % 32768 = 3025 ∨
      q % 32768 = 3161 ∨
      q % 32768 = 3217 ∨
      q % 32768 = 3246 ∨
      q % 32768 = 3309 ∨
      q % 32768 = 3766 ∨
      q % 32768 = 3837 ∨
      q % 32768 = 4294 ∨
      q % 32768 = 4553 ∨
      q % 32768 = 4713 ∨
      q % 32768 = 4846 ∨
      q % 32768 = 10334 ∨
      q % 32768 = 10381 ∨
      q % 32768 = 10398 ∨
      q % 32768 = 10417 ∨
      q % 32768 = 11217 ∨
      q % 32768 = 11353 ∨
      q % 32768 = 11409 ∨
      q % 32768 = 11438 ∨
      q % 32768 = 11501 ∨
      q % 32768 = 11958 ∨
      q % 32768 = 12029 ∨
      q % 32768 = 12486 ∨
      q % 32768 = 12745 ∨
      q % 32768 = 12905 ∨
      q % 32768 = 13038 ∨
      q % 32768 = 18526 ∨
      q % 32768 = 18573 ∨
      q % 32768 = 18590 ∨
      q % 32768 = 18609 ∨
      q % 32768 = 19409 ∨
      q % 32768 = 19545 ∨
      q % 32768 = 19601 ∨
      q % 32768 = 19630 ∨
      q % 32768 = 19693 ∨
      q % 32768 = 20150 ∨
      q % 32768 = 20221 ∨
      q % 32768 = 20678 ∨
      q % 32768 = 20937 ∨
      q % 32768 = 21097 ∨
      q % 32768 = 21230 ∨
      q % 32768 = 26718 ∨
      q % 32768 = 26765 ∨
      q % 32768 = 26782 ∨
      q % 32768 = 26801 ∨
      q % 32768 = 27601 ∨
      q % 32768 = 27737 ∨
      q % 32768 = 27793 ∨
      q % 32768 = 27822 ∨
      q % 32768 = 27885 ∨
      q % 32768 = 28342 ∨
      q % 32768 = 28413 ∨
      q % 32768 = 28870 ∨
      q % 32768 = 29129 ∨
      q % 32768 = 29289 ∨
      q % 32768 = 29422) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 2142 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2142 k).1, (OddMeeting23Shard3.meet21_2142 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2189 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2189 k).1, (OddMeeting23Shard3.meet21_2189 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2206 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2206 k).1, (OddMeeting23Shard3.meet21_2206 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2225 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2225 k).1, (OddMeeting23Shard3.meet21_2225 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3025 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3025 k).1, (OddMeeting23Shard3.meet21_3025 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3161 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3161 k).1, (OddMeeting23Shard3.meet21_3161 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3217 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3217 k).1, (OddMeeting23Shard3.meet21_3217 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3246 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3246 k).1, (OddMeeting23Shard3.meet21_3246 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3309 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3309 k).1, (OddMeeting23Shard3.meet21_3309 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3766 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3766 k).1, (OddMeeting23Shard3.meet21_3766 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3837 k).1, (OddMeeting23Shard3.meet21_3837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4294 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4294 k).1, (OddMeeting23Shard3.meet21_4294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4553 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4553 k).1, (OddMeeting23Shard3.meet21_4553 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4713 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4713 k).1, (OddMeeting23Shard3.meet21_4713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4846 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4846 k).1, (OddMeeting23Shard3.meet21_4846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2142 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2142 k).1, (OddMeeting23Shard3.meet21_2142 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2189 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2189 k).1, (OddMeeting23Shard3.meet21_2189 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2206 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2206 k).1, (OddMeeting23Shard3.meet21_2206 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2225 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2225 k).1, (OddMeeting23Shard3.meet21_2225 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3025 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3025 k).1, (OddMeeting23Shard3.meet21_3025 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3161 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3161 k).1, (OddMeeting23Shard3.meet21_3161 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3217 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3217 k).1, (OddMeeting23Shard3.meet21_3217 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3246 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3246 k).1, (OddMeeting23Shard3.meet21_3246 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3309 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3309 k).1, (OddMeeting23Shard3.meet21_3309 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3766 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3766 k).1, (OddMeeting23Shard3.meet21_3766 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3837 k).1, (OddMeeting23Shard3.meet21_3837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4294 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4294 k).1, (OddMeeting23Shard3.meet21_4294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4553 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4553 k).1, (OddMeeting23Shard3.meet21_4553 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4713 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4713 k).1, (OddMeeting23Shard3.meet21_4713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4846 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4846 k).1, (OddMeeting23Shard3.meet21_4846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2142 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2142 k).1, (OddMeeting23Shard3.meet21_2142 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2189 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2189 k).1, (OddMeeting23Shard3.meet21_2189 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2206 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2206 k).1, (OddMeeting23Shard3.meet21_2206 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2225 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2225 k).1, (OddMeeting23Shard3.meet21_2225 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3025 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3025 k).1, (OddMeeting23Shard3.meet21_3025 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3161 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3161 k).1, (OddMeeting23Shard3.meet21_3161 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3217 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3217 k).1, (OddMeeting23Shard3.meet21_3217 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3246 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3246 k).1, (OddMeeting23Shard3.meet21_3246 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3309 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3309 k).1, (OddMeeting23Shard3.meet21_3309 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3766 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3766 k).1, (OddMeeting23Shard3.meet21_3766 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3837 k).1, (OddMeeting23Shard3.meet21_3837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4294 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4294 k).1, (OddMeeting23Shard3.meet21_4294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4553 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4553 k).1, (OddMeeting23Shard3.meet21_4553 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4713 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4713 k).1, (OddMeeting23Shard3.meet21_4713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4846 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4846 k).1, (OddMeeting23Shard3.meet21_4846 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2142 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2142 k).1, (OddMeeting23Shard3.meet21_2142 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2189 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2189 k).1, (OddMeeting23Shard3.meet21_2189 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2206 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2206 k).1, (OddMeeting23Shard3.meet21_2206 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2225 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_2225 k).1, (OddMeeting23Shard3.meet21_2225 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3025 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3025 k).1, (OddMeeting23Shard3.meet21_3025 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3161 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3161 k).1, (OddMeeting23Shard3.meet21_3161 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3217 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3217 k).1, (OddMeeting23Shard3.meet21_3217 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3246 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3246 k).1, (OddMeeting23Shard3.meet21_3246 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3309 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3309 k).1, (OddMeeting23Shard3.meet21_3309 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3766 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3766 k).1, (OddMeeting23Shard3.meet21_3766 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3837 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_3837 k).1, (OddMeeting23Shard3.meet21_3837 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4294 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4294 k).1, (OddMeeting23Shard3.meet21_4294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4553 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4553 k).1, (OddMeeting23Shard3.meet21_4553 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4713 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4713 k).1, (OddMeeting23Shard3.meet21_4713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4846 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard3.meet21_4846 k).1, (OddMeeting23Shard3.meet21_4846 k).2]⟩

theorem paid23P16_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 2142 ∨
      q % 32768 = 2189 ∨
      q % 32768 = 2206 ∨
      q % 32768 = 2225 ∨
      q % 32768 = 3025 ∨
      q % 32768 = 3161 ∨
      q % 32768 = 3217 ∨
      q % 32768 = 3246 ∨
      q % 32768 = 3309 ∨
      q % 32768 = 3766 ∨
      q % 32768 = 3837 ∨
      q % 32768 = 4294 ∨
      q % 32768 = 4553 ∨
      q % 32768 = 4713 ∨
      q % 32768 = 4846 ∨
      q % 32768 = 10334 ∨
      q % 32768 = 10381 ∨
      q % 32768 = 10398 ∨
      q % 32768 = 10417 ∨
      q % 32768 = 11217 ∨
      q % 32768 = 11353 ∨
      q % 32768 = 11409 ∨
      q % 32768 = 11438 ∨
      q % 32768 = 11501 ∨
      q % 32768 = 11958 ∨
      q % 32768 = 12029 ∨
      q % 32768 = 12486 ∨
      q % 32768 = 12745 ∨
      q % 32768 = 12905 ∨
      q % 32768 = 13038 ∨
      q % 32768 = 18526 ∨
      q % 32768 = 18573 ∨
      q % 32768 = 18590 ∨
      q % 32768 = 18609 ∨
      q % 32768 = 19409 ∨
      q % 32768 = 19545 ∨
      q % 32768 = 19601 ∨
      q % 32768 = 19630 ∨
      q % 32768 = 19693 ∨
      q % 32768 = 20150 ∨
      q % 32768 = 20221 ∨
      q % 32768 = 20678 ∨
      q % 32768 = 20937 ∨
      q % 32768 = 21097 ∨
      q % 32768 = 21230 ∨
      q % 32768 = 26718 ∨
      q % 32768 = 26765 ∨
      q % 32768 = 26782 ∨
      q % 32768 = 26801 ∨
      q % 32768 = 27601 ∨
      q % 32768 = 27737 ∨
      q % 32768 = 27793 ∨
      q % 32768 = 27822 ∨
      q % 32768 = 27885 ∨
      q % 32768 = 28342 ∨
      q % 32768 = 28413 ∨
      q % 32768 = 28870 ∨
      q % 32768 = 29129 ∨
      q % 32768 = 29289 ∨
      q % 32768 = 29422) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P16_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P16_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 2142 ∨
      q % 32768 = 2189 ∨
      q % 32768 = 2206 ∨
      q % 32768 = 2225 ∨
      q % 32768 = 3025 ∨
      q % 32768 = 3161 ∨
      q % 32768 = 3217 ∨
      q % 32768 = 3246 ∨
      q % 32768 = 3309 ∨
      q % 32768 = 3766 ∨
      q % 32768 = 3837 ∨
      q % 32768 = 4294 ∨
      q % 32768 = 4553 ∨
      q % 32768 = 4713 ∨
      q % 32768 = 4846 ∨
      q % 32768 = 10334 ∨
      q % 32768 = 10381 ∨
      q % 32768 = 10398 ∨
      q % 32768 = 10417 ∨
      q % 32768 = 11217 ∨
      q % 32768 = 11353 ∨
      q % 32768 = 11409 ∨
      q % 32768 = 11438 ∨
      q % 32768 = 11501 ∨
      q % 32768 = 11958 ∨
      q % 32768 = 12029 ∨
      q % 32768 = 12486 ∨
      q % 32768 = 12745 ∨
      q % 32768 = 12905 ∨
      q % 32768 = 13038 ∨
      q % 32768 = 18526 ∨
      q % 32768 = 18573 ∨
      q % 32768 = 18590 ∨
      q % 32768 = 18609 ∨
      q % 32768 = 19409 ∨
      q % 32768 = 19545 ∨
      q % 32768 = 19601 ∨
      q % 32768 = 19630 ∨
      q % 32768 = 19693 ∨
      q % 32768 = 20150 ∨
      q % 32768 = 20221 ∨
      q % 32768 = 20678 ∨
      q % 32768 = 20937 ∨
      q % 32768 = 21097 ∨
      q % 32768 = 21230 ∨
      q % 32768 = 26718 ∨
      q % 32768 = 26765 ∨
      q % 32768 = 26782 ∨
      q % 32768 = 26801 ∨
      q % 32768 = 27601 ∨
      q % 32768 = 27737 ∨
      q % 32768 = 27793 ∨
      q % 32768 = 27822 ∨
      q % 32768 = 27885 ∨
      q % 32768 = 28342 ∨
      q % 32768 = 28413 ∨
      q % 32768 = 28870 ∨
      q % 32768 = 29129 ∨
      q % 32768 = 29289 ∨
      q % 32768 = 29422) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P16_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P16
