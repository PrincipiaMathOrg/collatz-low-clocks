import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard0

/-! OddPaidSource23P10 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P10

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P10_of_mod {q : ℕ}
    (hq : q % 32768 = 28233 ∨
      q % 32768 = 28329 ∨
      q % 32768 = 28337 ∨
      q % 32768 = 28637 ∨
      q % 32768 = 28702 ∨
      q % 32768 = 28745 ∨
      q % 32768 = 28765 ∨
      q % 32768 = 28873 ∨
      q % 32768 = 29017 ∨
      q % 32768 = 29105 ∨
      q % 32768 = 29149 ∨
      q % 32768 = 29257 ∨
      q % 32768 = 29353 ∨
      q % 32768 = 29533 ∨
      q % 32768 = 29609 ∨
      q % 32768 = 29614 ∨
      q % 32768 = 29641 ∨
      q % 32768 = 29661 ∨
      q % 32768 = 29726 ∨
      q % 32768 = 29769 ∨
      q % 32768 = 29789 ∨
      q % 32768 = 29853 ∨
      q % 32768 = 29897 ∨
      q % 32768 = 30129 ∨
      q % 32768 = 30173 ∨
      q % 32768 = 30241 ∨
      q % 32768 = 30281 ∨
      q % 32768 = 30377 ∨
      q % 32768 = 30385 ∨
      q % 32768 = 30685 ∨
      q % 32768 = 30750 ∨
      q % 32768 = 30793 ∨
      q % 32768 = 30813 ∨
      q % 32768 = 30921 ∨
      q % 32768 = 31065 ∨
      q % 32768 = 31153 ∨
      q % 32768 = 31197 ∨
      q % 32768 = 31305 ∨
      q % 32768 = 31401 ∨
      q % 32768 = 31581 ∨
      q % 32768 = 31657 ∨
      q % 32768 = 31662 ∨
      q % 32768 = 31689 ∨
      q % 32768 = 31709 ∨
      q % 32768 = 31774 ∨
      q % 32768 = 31817 ∨
      q % 32768 = 31837 ∨
      q % 32768 = 31901 ∨
      q % 32768 = 31945 ∨
      q % 32768 = 32177 ∨
      q % 32768 = 32221 ∨
      q % 32768 = 32289 ∨
      q % 32768 = 32329 ∨
      q % 32768 = 32425 ∨
      q % 32768 = 32433 ∨
      q % 32768 = 32733) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 681 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_681 k).1, (OddMeeting23Shard0.meet18_681 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1713 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1713 k).1, (OddMeeting23Shard0.meet19_1713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_30 k).1, (OddMeeting23Shard0.meet18_30 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 93 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_93 k).1, (OddMeeting23Shard0.meet18_93 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 201 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_201 k).1, (OddMeeting23Shard0.meet18_201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 345 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_345 k).1, (OddMeeting23Shard0.meet19_345 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 433 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_433 k).1, (OddMeeting23Shard0.meet18_433 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 681 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_681 k).1, (OddMeeting23Shard0.meet18_681 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 861 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_861 k).1, (OddMeeting23Shard0.meet19_861 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 937 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_937 k).1, (OddMeeting23Shard0.meet19_937 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 942 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_942 k).1, (OddMeeting23Shard0.meet19_942 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 969 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_969 k).1, (OddMeeting23Shard0.meet19_969 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_30 k).1, (OddMeeting23Shard0.meet18_30 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 93 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_93 k).1, (OddMeeting23Shard0.meet18_93 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1181 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1181 k).1, (OddMeeting23Shard0.meet19_1181 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 201 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_201 k).1, (OddMeeting23Shard0.meet18_201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 433 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_433 k).1, (OddMeeting23Shard0.meet18_433 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1569 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1569 k).1, (OddMeeting23Shard0.meet19_1569 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 681 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_681 k).1, (OddMeeting23Shard0.meet18_681 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1713 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1713 k).1, (OddMeeting23Shard0.meet19_1713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_30 k).1, (OddMeeting23Shard0.meet18_30 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 93 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_93 k).1, (OddMeeting23Shard0.meet18_93 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 201 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_201 k).1, (OddMeeting23Shard0.meet18_201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 345 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_345 k).1, (OddMeeting23Shard0.meet19_345 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 433 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_433 k).1, (OddMeeting23Shard0.meet18_433 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 681 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_681 k).1, (OddMeeting23Shard0.meet18_681 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 861 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_861 k).1, (OddMeeting23Shard0.meet19_861 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 937 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_937 k).1, (OddMeeting23Shard0.meet19_937 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 942 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_942 k).1, (OddMeeting23Shard0.meet19_942 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 969 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_969 k).1, (OddMeeting23Shard0.meet19_969 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_30 k).1, (OddMeeting23Shard0.meet18_30 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 93 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_93 k).1, (OddMeeting23Shard0.meet18_93 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1181 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1181 k).1, (OddMeeting23Shard0.meet19_1181 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 201 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_201 k).1, (OddMeeting23Shard0.meet18_201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 433 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_433 k).1, (OddMeeting23Shard0.meet18_433 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1569 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1569 k).1, (OddMeeting23Shard0.meet19_1569 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 73 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_73 k).1, (OddMeeting23Shard0.meet17_73 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 681 + 1024 * k := ⟨q / 1024, by omega⟩
    rw [hk]
    exact ⟨18, by rw [(OddMeeting23Shard0.meet18_681 k).1, (OddMeeting23Shard0.meet18_681 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1713 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard0.meet19_1713 k).1, (OddMeeting23Shard0.meet19_1713 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 477 + 512 * k := ⟨q / 512, by omega⟩
    rw [hk]
    exact ⟨17, by rw [(OddMeeting23Shard0.meet17_477 k).1, (OddMeeting23Shard0.meet17_477 k).2]⟩

theorem paid23P10_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 28233 ∨
      q % 32768 = 28329 ∨
      q % 32768 = 28337 ∨
      q % 32768 = 28637 ∨
      q % 32768 = 28702 ∨
      q % 32768 = 28745 ∨
      q % 32768 = 28765 ∨
      q % 32768 = 28873 ∨
      q % 32768 = 29017 ∨
      q % 32768 = 29105 ∨
      q % 32768 = 29149 ∨
      q % 32768 = 29257 ∨
      q % 32768 = 29353 ∨
      q % 32768 = 29533 ∨
      q % 32768 = 29609 ∨
      q % 32768 = 29614 ∨
      q % 32768 = 29641 ∨
      q % 32768 = 29661 ∨
      q % 32768 = 29726 ∨
      q % 32768 = 29769 ∨
      q % 32768 = 29789 ∨
      q % 32768 = 29853 ∨
      q % 32768 = 29897 ∨
      q % 32768 = 30129 ∨
      q % 32768 = 30173 ∨
      q % 32768 = 30241 ∨
      q % 32768 = 30281 ∨
      q % 32768 = 30377 ∨
      q % 32768 = 30385 ∨
      q % 32768 = 30685 ∨
      q % 32768 = 30750 ∨
      q % 32768 = 30793 ∨
      q % 32768 = 30813 ∨
      q % 32768 = 30921 ∨
      q % 32768 = 31065 ∨
      q % 32768 = 31153 ∨
      q % 32768 = 31197 ∨
      q % 32768 = 31305 ∨
      q % 32768 = 31401 ∨
      q % 32768 = 31581 ∨
      q % 32768 = 31657 ∨
      q % 32768 = 31662 ∨
      q % 32768 = 31689 ∨
      q % 32768 = 31709 ∨
      q % 32768 = 31774 ∨
      q % 32768 = 31817 ∨
      q % 32768 = 31837 ∨
      q % 32768 = 31901 ∨
      q % 32768 = 31945 ∨
      q % 32768 = 32177 ∨
      q % 32768 = 32221 ∨
      q % 32768 = 32289 ∨
      q % 32768 = 32329 ∨
      q % 32768 = 32425 ∨
      q % 32768 = 32433 ∨
      q % 32768 = 32733) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P10_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P10_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 28233 ∨
      q % 32768 = 28329 ∨
      q % 32768 = 28337 ∨
      q % 32768 = 28637 ∨
      q % 32768 = 28702 ∨
      q % 32768 = 28745 ∨
      q % 32768 = 28765 ∨
      q % 32768 = 28873 ∨
      q % 32768 = 29017 ∨
      q % 32768 = 29105 ∨
      q % 32768 = 29149 ∨
      q % 32768 = 29257 ∨
      q % 32768 = 29353 ∨
      q % 32768 = 29533 ∨
      q % 32768 = 29609 ∨
      q % 32768 = 29614 ∨
      q % 32768 = 29641 ∨
      q % 32768 = 29661 ∨
      q % 32768 = 29726 ∨
      q % 32768 = 29769 ∨
      q % 32768 = 29789 ∨
      q % 32768 = 29853 ∨
      q % 32768 = 29897 ∨
      q % 32768 = 30129 ∨
      q % 32768 = 30173 ∨
      q % 32768 = 30241 ∨
      q % 32768 = 30281 ∨
      q % 32768 = 30377 ∨
      q % 32768 = 30385 ∨
      q % 32768 = 30685 ∨
      q % 32768 = 30750 ∨
      q % 32768 = 30793 ∨
      q % 32768 = 30813 ∨
      q % 32768 = 30921 ∨
      q % 32768 = 31065 ∨
      q % 32768 = 31153 ∨
      q % 32768 = 31197 ∨
      q % 32768 = 31305 ∨
      q % 32768 = 31401 ∨
      q % 32768 = 31581 ∨
      q % 32768 = 31657 ∨
      q % 32768 = 31662 ∨
      q % 32768 = 31689 ∨
      q % 32768 = 31709 ∨
      q % 32768 = 31774 ∨
      q % 32768 = 31817 ∨
      q % 32768 = 31837 ∨
      q % 32768 = 31901 ∨
      q % 32768 = 31945 ∨
      q % 32768 = 32177 ∨
      q % 32768 = 32221 ∨
      q % 32768 = 32289 ∨
      q % 32768 = 32329 ∨
      q % 32768 = 32425 ∨
      q % 32768 = 32433 ∨
      q % 32768 = 32733) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P10_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P10
