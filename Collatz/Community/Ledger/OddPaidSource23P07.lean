import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard0

/-! OddPaidSource23P07 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P07

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P07_of_mod {q : ℕ}
    (hq : q % 32768 = 14001 ∨
      q % 32768 = 14301 ∨
      q % 32768 = 14366 ∨
      q % 32768 = 14409 ∨
      q % 32768 = 14429 ∨
      q % 32768 = 14537 ∨
      q % 32768 = 14681 ∨
      q % 32768 = 14769 ∨
      q % 32768 = 14813 ∨
      q % 32768 = 14921 ∨
      q % 32768 = 15017 ∨
      q % 32768 = 15197 ∨
      q % 32768 = 15273 ∨
      q % 32768 = 15278 ∨
      q % 32768 = 15305 ∨
      q % 32768 = 15325 ∨
      q % 32768 = 15390 ∨
      q % 32768 = 15433 ∨
      q % 32768 = 15453 ∨
      q % 32768 = 15517 ∨
      q % 32768 = 15561 ∨
      q % 32768 = 15793 ∨
      q % 32768 = 15837 ∨
      q % 32768 = 15905 ∨
      q % 32768 = 15945 ∨
      q % 32768 = 16041 ∨
      q % 32768 = 16049 ∨
      q % 32768 = 16349 ∨
      q % 32768 = 16414 ∨
      q % 32768 = 16457 ∨
      q % 32768 = 16477 ∨
      q % 32768 = 16585 ∨
      q % 32768 = 16729 ∨
      q % 32768 = 16817 ∨
      q % 32768 = 16861 ∨
      q % 32768 = 16969 ∨
      q % 32768 = 17065 ∨
      q % 32768 = 17245 ∨
      q % 32768 = 17321 ∨
      q % 32768 = 17326 ∨
      q % 32768 = 17353 ∨
      q % 32768 = 17373 ∨
      q % 32768 = 17438 ∨
      q % 32768 = 17481 ∨
      q % 32768 = 17501 ∨
      q % 32768 = 17565 ∨
      q % 32768 = 17609 ∨
      q % 32768 = 17841 ∨
      q % 32768 = 17885 ∨
      q % 32768 = 17953 ∨
      q % 32768 = 17993 ∨
      q % 32768 = 18089 ∨
      q % 32768 = 18097 ∨
      q % 32768 = 18397 ∨
      q % 32768 = 18462 ∨
      q % 32768 = 18505 ∨
      q % 32768 = 18525 ∨
      q % 32768 = 18633 ∨
      q % 32768 = 18777 ∨
      q % 32768 = 18865) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P07_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 14001 ∨
      q % 32768 = 14301 ∨
      q % 32768 = 14366 ∨
      q % 32768 = 14409 ∨
      q % 32768 = 14429 ∨
      q % 32768 = 14537 ∨
      q % 32768 = 14681 ∨
      q % 32768 = 14769 ∨
      q % 32768 = 14813 ∨
      q % 32768 = 14921 ∨
      q % 32768 = 15017 ∨
      q % 32768 = 15197 ∨
      q % 32768 = 15273 ∨
      q % 32768 = 15278 ∨
      q % 32768 = 15305 ∨
      q % 32768 = 15325 ∨
      q % 32768 = 15390 ∨
      q % 32768 = 15433 ∨
      q % 32768 = 15453 ∨
      q % 32768 = 15517 ∨
      q % 32768 = 15561 ∨
      q % 32768 = 15793 ∨
      q % 32768 = 15837 ∨
      q % 32768 = 15905 ∨
      q % 32768 = 15945 ∨
      q % 32768 = 16041 ∨
      q % 32768 = 16049 ∨
      q % 32768 = 16349 ∨
      q % 32768 = 16414 ∨
      q % 32768 = 16457 ∨
      q % 32768 = 16477 ∨
      q % 32768 = 16585 ∨
      q % 32768 = 16729 ∨
      q % 32768 = 16817 ∨
      q % 32768 = 16861 ∨
      q % 32768 = 16969 ∨
      q % 32768 = 17065 ∨
      q % 32768 = 17245 ∨
      q % 32768 = 17321 ∨
      q % 32768 = 17326 ∨
      q % 32768 = 17353 ∨
      q % 32768 = 17373 ∨
      q % 32768 = 17438 ∨
      q % 32768 = 17481 ∨
      q % 32768 = 17501 ∨
      q % 32768 = 17565 ∨
      q % 32768 = 17609 ∨
      q % 32768 = 17841 ∨
      q % 32768 = 17885 ∨
      q % 32768 = 17953 ∨
      q % 32768 = 17993 ∨
      q % 32768 = 18089 ∨
      q % 32768 = 18097 ∨
      q % 32768 = 18397 ∨
      q % 32768 = 18462 ∨
      q % 32768 = 18505 ∨
      q % 32768 = 18525 ∨
      q % 32768 = 18633 ∨
      q % 32768 = 18777 ∨
      q % 32768 = 18865) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P07_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P07_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 14001 ∨
      q % 32768 = 14301 ∨
      q % 32768 = 14366 ∨
      q % 32768 = 14409 ∨
      q % 32768 = 14429 ∨
      q % 32768 = 14537 ∨
      q % 32768 = 14681 ∨
      q % 32768 = 14769 ∨
      q % 32768 = 14813 ∨
      q % 32768 = 14921 ∨
      q % 32768 = 15017 ∨
      q % 32768 = 15197 ∨
      q % 32768 = 15273 ∨
      q % 32768 = 15278 ∨
      q % 32768 = 15305 ∨
      q % 32768 = 15325 ∨
      q % 32768 = 15390 ∨
      q % 32768 = 15433 ∨
      q % 32768 = 15453 ∨
      q % 32768 = 15517 ∨
      q % 32768 = 15561 ∨
      q % 32768 = 15793 ∨
      q % 32768 = 15837 ∨
      q % 32768 = 15905 ∨
      q % 32768 = 15945 ∨
      q % 32768 = 16041 ∨
      q % 32768 = 16049 ∨
      q % 32768 = 16349 ∨
      q % 32768 = 16414 ∨
      q % 32768 = 16457 ∨
      q % 32768 = 16477 ∨
      q % 32768 = 16585 ∨
      q % 32768 = 16729 ∨
      q % 32768 = 16817 ∨
      q % 32768 = 16861 ∨
      q % 32768 = 16969 ∨
      q % 32768 = 17065 ∨
      q % 32768 = 17245 ∨
      q % 32768 = 17321 ∨
      q % 32768 = 17326 ∨
      q % 32768 = 17353 ∨
      q % 32768 = 17373 ∨
      q % 32768 = 17438 ∨
      q % 32768 = 17481 ∨
      q % 32768 = 17501 ∨
      q % 32768 = 17565 ∨
      q % 32768 = 17609 ∨
      q % 32768 = 17841 ∨
      q % 32768 = 17885 ∨
      q % 32768 = 17953 ∨
      q % 32768 = 17993 ∨
      q % 32768 = 18089 ∨
      q % 32768 = 18097 ∨
      q % 32768 = 18397 ∨
      q % 32768 = 18462 ∨
      q % 32768 = 18505 ∨
      q % 32768 = 18525 ∨
      q % 32768 = 18633 ∨
      q % 32768 = 18777 ∨
      q % 32768 = 18865) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P07_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P07
