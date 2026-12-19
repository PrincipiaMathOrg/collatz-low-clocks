import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard0

/-! OddPaidSource23P08 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P08

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P08_of_mod {q : ℕ}
    (hq : q % 32768 = 18909 ∨
      q % 32768 = 19017 ∨
      q % 32768 = 19113 ∨
      q % 32768 = 19293 ∨
      q % 32768 = 19369 ∨
      q % 32768 = 19374 ∨
      q % 32768 = 19401 ∨
      q % 32768 = 19421 ∨
      q % 32768 = 19486 ∨
      q % 32768 = 19529 ∨
      q % 32768 = 19549 ∨
      q % 32768 = 19613 ∨
      q % 32768 = 19657 ∨
      q % 32768 = 19889 ∨
      q % 32768 = 19933 ∨
      q % 32768 = 20001 ∨
      q % 32768 = 20041 ∨
      q % 32768 = 20137 ∨
      q % 32768 = 20145 ∨
      q % 32768 = 20445 ∨
      q % 32768 = 20510 ∨
      q % 32768 = 20553 ∨
      q % 32768 = 20573 ∨
      q % 32768 = 20681 ∨
      q % 32768 = 20825 ∨
      q % 32768 = 20913 ∨
      q % 32768 = 20957 ∨
      q % 32768 = 21065 ∨
      q % 32768 = 21161 ∨
      q % 32768 = 21341 ∨
      q % 32768 = 21417 ∨
      q % 32768 = 21422 ∨
      q % 32768 = 21449 ∨
      q % 32768 = 21469 ∨
      q % 32768 = 21534 ∨
      q % 32768 = 21577 ∨
      q % 32768 = 21597 ∨
      q % 32768 = 21661 ∨
      q % 32768 = 21705 ∨
      q % 32768 = 21937 ∨
      q % 32768 = 21981 ∨
      q % 32768 = 22049 ∨
      q % 32768 = 22089 ∨
      q % 32768 = 22185 ∨
      q % 32768 = 22193 ∨
      q % 32768 = 22493 ∨
      q % 32768 = 22558 ∨
      q % 32768 = 22601 ∨
      q % 32768 = 22621 ∨
      q % 32768 = 22729 ∨
      q % 32768 = 22873 ∨
      q % 32768 = 22961 ∨
      q % 32768 = 23005 ∨
      q % 32768 = 23113 ∨
      q % 32768 = 23209 ∨
      q % 32768 = 23389 ∨
      q % 32768 = 23465 ∨
      q % 32768 = 23470 ∨
      q % 32768 = 23497 ∨
      q % 32768 = 23517) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P08_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 18909 ∨
      q % 32768 = 19017 ∨
      q % 32768 = 19113 ∨
      q % 32768 = 19293 ∨
      q % 32768 = 19369 ∨
      q % 32768 = 19374 ∨
      q % 32768 = 19401 ∨
      q % 32768 = 19421 ∨
      q % 32768 = 19486 ∨
      q % 32768 = 19529 ∨
      q % 32768 = 19549 ∨
      q % 32768 = 19613 ∨
      q % 32768 = 19657 ∨
      q % 32768 = 19889 ∨
      q % 32768 = 19933 ∨
      q % 32768 = 20001 ∨
      q % 32768 = 20041 ∨
      q % 32768 = 20137 ∨
      q % 32768 = 20145 ∨
      q % 32768 = 20445 ∨
      q % 32768 = 20510 ∨
      q % 32768 = 20553 ∨
      q % 32768 = 20573 ∨
      q % 32768 = 20681 ∨
      q % 32768 = 20825 ∨
      q % 32768 = 20913 ∨
      q % 32768 = 20957 ∨
      q % 32768 = 21065 ∨
      q % 32768 = 21161 ∨
      q % 32768 = 21341 ∨
      q % 32768 = 21417 ∨
      q % 32768 = 21422 ∨
      q % 32768 = 21449 ∨
      q % 32768 = 21469 ∨
      q % 32768 = 21534 ∨
      q % 32768 = 21577 ∨
      q % 32768 = 21597 ∨
      q % 32768 = 21661 ∨
      q % 32768 = 21705 ∨
      q % 32768 = 21937 ∨
      q % 32768 = 21981 ∨
      q % 32768 = 22049 ∨
      q % 32768 = 22089 ∨
      q % 32768 = 22185 ∨
      q % 32768 = 22193 ∨
      q % 32768 = 22493 ∨
      q % 32768 = 22558 ∨
      q % 32768 = 22601 ∨
      q % 32768 = 22621 ∨
      q % 32768 = 22729 ∨
      q % 32768 = 22873 ∨
      q % 32768 = 22961 ∨
      q % 32768 = 23005 ∨
      q % 32768 = 23113 ∨
      q % 32768 = 23209 ∨
      q % 32768 = 23389 ∨
      q % 32768 = 23465 ∨
      q % 32768 = 23470 ∨
      q % 32768 = 23497 ∨
      q % 32768 = 23517) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P08_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P08_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 18909 ∨
      q % 32768 = 19017 ∨
      q % 32768 = 19113 ∨
      q % 32768 = 19293 ∨
      q % 32768 = 19369 ∨
      q % 32768 = 19374 ∨
      q % 32768 = 19401 ∨
      q % 32768 = 19421 ∨
      q % 32768 = 19486 ∨
      q % 32768 = 19529 ∨
      q % 32768 = 19549 ∨
      q % 32768 = 19613 ∨
      q % 32768 = 19657 ∨
      q % 32768 = 19889 ∨
      q % 32768 = 19933 ∨
      q % 32768 = 20001 ∨
      q % 32768 = 20041 ∨
      q % 32768 = 20137 ∨
      q % 32768 = 20145 ∨
      q % 32768 = 20445 ∨
      q % 32768 = 20510 ∨
      q % 32768 = 20553 ∨
      q % 32768 = 20573 ∨
      q % 32768 = 20681 ∨
      q % 32768 = 20825 ∨
      q % 32768 = 20913 ∨
      q % 32768 = 20957 ∨
      q % 32768 = 21065 ∨
      q % 32768 = 21161 ∨
      q % 32768 = 21341 ∨
      q % 32768 = 21417 ∨
      q % 32768 = 21422 ∨
      q % 32768 = 21449 ∨
      q % 32768 = 21469 ∨
      q % 32768 = 21534 ∨
      q % 32768 = 21577 ∨
      q % 32768 = 21597 ∨
      q % 32768 = 21661 ∨
      q % 32768 = 21705 ∨
      q % 32768 = 21937 ∨
      q % 32768 = 21981 ∨
      q % 32768 = 22049 ∨
      q % 32768 = 22089 ∨
      q % 32768 = 22185 ∨
      q % 32768 = 22193 ∨
      q % 32768 = 22493 ∨
      q % 32768 = 22558 ∨
      q % 32768 = 22601 ∨
      q % 32768 = 22621 ∨
      q % 32768 = 22729 ∨
      q % 32768 = 22873 ∨
      q % 32768 = 22961 ∨
      q % 32768 = 23005 ∨
      q % 32768 = 23113 ∨
      q % 32768 = 23209 ∨
      q % 32768 = 23389 ∨
      q % 32768 = 23465 ∨
      q % 32768 = 23470 ∨
      q % 32768 = 23497 ∨
      q % 32768 = 23517) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P08_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P08
