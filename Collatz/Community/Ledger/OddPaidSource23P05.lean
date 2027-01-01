import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard0

/-! OddPaidSource23P05 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P05

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P05_of_mod {q : ℕ}
    (hq : q % 32768 = 4777 ∨
      q % 32768 = 4957 ∨
      q % 32768 = 5033 ∨
      q % 32768 = 5038 ∨
      q % 32768 = 5065 ∨
      q % 32768 = 5085 ∨
      q % 32768 = 5150 ∨
      q % 32768 = 5193 ∨
      q % 32768 = 5213 ∨
      q % 32768 = 5277 ∨
      q % 32768 = 5321 ∨
      q % 32768 = 5553 ∨
      q % 32768 = 5597 ∨
      q % 32768 = 5665 ∨
      q % 32768 = 5705 ∨
      q % 32768 = 5801 ∨
      q % 32768 = 5809 ∨
      q % 32768 = 6109 ∨
      q % 32768 = 6174 ∨
      q % 32768 = 6217 ∨
      q % 32768 = 6237 ∨
      q % 32768 = 6345 ∨
      q % 32768 = 6489 ∨
      q % 32768 = 6577 ∨
      q % 32768 = 6621 ∨
      q % 32768 = 6729 ∨
      q % 32768 = 6825 ∨
      q % 32768 = 7005 ∨
      q % 32768 = 7081 ∨
      q % 32768 = 7086 ∨
      q % 32768 = 7113 ∨
      q % 32768 = 7133 ∨
      q % 32768 = 7198 ∨
      q % 32768 = 7241 ∨
      q % 32768 = 7261 ∨
      q % 32768 = 7325 ∨
      q % 32768 = 7369 ∨
      q % 32768 = 7601 ∨
      q % 32768 = 7645 ∨
      q % 32768 = 7713 ∨
      q % 32768 = 7753 ∨
      q % 32768 = 7849 ∨
      q % 32768 = 7857 ∨
      q % 32768 = 8157 ∨
      q % 32768 = 8222 ∨
      q % 32768 = 8265 ∨
      q % 32768 = 8285 ∨
      q % 32768 = 8393 ∨
      q % 32768 = 8537 ∨
      q % 32768 = 8625 ∨
      q % 32768 = 8669 ∨
      q % 32768 = 8777 ∨
      q % 32768 = 8873 ∨
      q % 32768 = 9053 ∨
      q % 32768 = 9129 ∨
      q % 32768 = 9134 ∨
      q % 32768 = 9161 ∨
      q % 32768 = 9181 ∨
      q % 32768 = 9246 ∨
      q % 32768 = 9289) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P05_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 4777 ∨
      q % 32768 = 4957 ∨
      q % 32768 = 5033 ∨
      q % 32768 = 5038 ∨
      q % 32768 = 5065 ∨
      q % 32768 = 5085 ∨
      q % 32768 = 5150 ∨
      q % 32768 = 5193 ∨
      q % 32768 = 5213 ∨
      q % 32768 = 5277 ∨
      q % 32768 = 5321 ∨
      q % 32768 = 5553 ∨
      q % 32768 = 5597 ∨
      q % 32768 = 5665 ∨
      q % 32768 = 5705 ∨
      q % 32768 = 5801 ∨
      q % 32768 = 5809 ∨
      q % 32768 = 6109 ∨
      q % 32768 = 6174 ∨
      q % 32768 = 6217 ∨
      q % 32768 = 6237 ∨
      q % 32768 = 6345 ∨
      q % 32768 = 6489 ∨
      q % 32768 = 6577 ∨
      q % 32768 = 6621 ∨
      q % 32768 = 6729 ∨
      q % 32768 = 6825 ∨
      q % 32768 = 7005 ∨
      q % 32768 = 7081 ∨
      q % 32768 = 7086 ∨
      q % 32768 = 7113 ∨
      q % 32768 = 7133 ∨
      q % 32768 = 7198 ∨
      q % 32768 = 7241 ∨
      q % 32768 = 7261 ∨
      q % 32768 = 7325 ∨
      q % 32768 = 7369 ∨
      q % 32768 = 7601 ∨
      q % 32768 = 7645 ∨
      q % 32768 = 7713 ∨
      q % 32768 = 7753 ∨
      q % 32768 = 7849 ∨
      q % 32768 = 7857 ∨
      q % 32768 = 8157 ∨
      q % 32768 = 8222 ∨
      q % 32768 = 8265 ∨
      q % 32768 = 8285 ∨
      q % 32768 = 8393 ∨
      q % 32768 = 8537 ∨
      q % 32768 = 8625 ∨
      q % 32768 = 8669 ∨
      q % 32768 = 8777 ∨
      q % 32768 = 8873 ∨
      q % 32768 = 9053 ∨
      q % 32768 = 9129 ∨
      q % 32768 = 9134 ∨
      q % 32768 = 9161 ∨
      q % 32768 = 9181 ∨
      q % 32768 = 9246 ∨
      q % 32768 = 9289) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P05_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P05_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 4777 ∨
      q % 32768 = 4957 ∨
      q % 32768 = 5033 ∨
      q % 32768 = 5038 ∨
      q % 32768 = 5065 ∨
      q % 32768 = 5085 ∨
      q % 32768 = 5150 ∨
      q % 32768 = 5193 ∨
      q % 32768 = 5213 ∨
      q % 32768 = 5277 ∨
      q % 32768 = 5321 ∨
      q % 32768 = 5553 ∨
      q % 32768 = 5597 ∨
      q % 32768 = 5665 ∨
      q % 32768 = 5705 ∨
      q % 32768 = 5801 ∨
      q % 32768 = 5809 ∨
      q % 32768 = 6109 ∨
      q % 32768 = 6174 ∨
      q % 32768 = 6217 ∨
      q % 32768 = 6237 ∨
      q % 32768 = 6345 ∨
      q % 32768 = 6489 ∨
      q % 32768 = 6577 ∨
      q % 32768 = 6621 ∨
      q % 32768 = 6729 ∨
      q % 32768 = 6825 ∨
      q % 32768 = 7005 ∨
      q % 32768 = 7081 ∨
      q % 32768 = 7086 ∨
      q % 32768 = 7113 ∨
      q % 32768 = 7133 ∨
      q % 32768 = 7198 ∨
      q % 32768 = 7241 ∨
      q % 32768 = 7261 ∨
      q % 32768 = 7325 ∨
      q % 32768 = 7369 ∨
      q % 32768 = 7601 ∨
      q % 32768 = 7645 ∨
      q % 32768 = 7713 ∨
      q % 32768 = 7753 ∨
      q % 32768 = 7849 ∨
      q % 32768 = 7857 ∨
      q % 32768 = 8157 ∨
      q % 32768 = 8222 ∨
      q % 32768 = 8265 ∨
      q % 32768 = 8285 ∨
      q % 32768 = 8393 ∨
      q % 32768 = 8537 ∨
      q % 32768 = 8625 ∨
      q % 32768 = 8669 ∨
      q % 32768 = 8777 ∨
      q % 32768 = 8873 ∨
      q % 32768 = 9053 ∨
      q % 32768 = 9129 ∨
      q % 32768 = 9134 ∨
      q % 32768 = 9161 ∨
      q % 32768 = 9181 ∨
      q % 32768 = 9246 ∨
      q % 32768 = 9289) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P05_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P05
