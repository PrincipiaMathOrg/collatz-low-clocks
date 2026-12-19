import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard0

/-! OddPaidSource23P09 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P09

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P09_of_mod {q : ℕ}
    (hq : q % 32768 = 23582 ∨
      q % 32768 = 23625 ∨
      q % 32768 = 23645 ∨
      q % 32768 = 23709 ∨
      q % 32768 = 23753 ∨
      q % 32768 = 23985 ∨
      q % 32768 = 24029 ∨
      q % 32768 = 24097 ∨
      q % 32768 = 24137 ∨
      q % 32768 = 24233 ∨
      q % 32768 = 24241 ∨
      q % 32768 = 24541 ∨
      q % 32768 = 24606 ∨
      q % 32768 = 24649 ∨
      q % 32768 = 24669 ∨
      q % 32768 = 24777 ∨
      q % 32768 = 24921 ∨
      q % 32768 = 25009 ∨
      q % 32768 = 25053 ∨
      q % 32768 = 25161 ∨
      q % 32768 = 25257 ∨
      q % 32768 = 25437 ∨
      q % 32768 = 25513 ∨
      q % 32768 = 25518 ∨
      q % 32768 = 25545 ∨
      q % 32768 = 25565 ∨
      q % 32768 = 25630 ∨
      q % 32768 = 25673 ∨
      q % 32768 = 25693 ∨
      q % 32768 = 25757 ∨
      q % 32768 = 25801 ∨
      q % 32768 = 26033 ∨
      q % 32768 = 26077 ∨
      q % 32768 = 26145 ∨
      q % 32768 = 26185 ∨
      q % 32768 = 26281 ∨
      q % 32768 = 26289 ∨
      q % 32768 = 26589 ∨
      q % 32768 = 26654 ∨
      q % 32768 = 26697 ∨
      q % 32768 = 26717 ∨
      q % 32768 = 26825 ∨
      q % 32768 = 26969 ∨
      q % 32768 = 27057 ∨
      q % 32768 = 27101 ∨
      q % 32768 = 27209 ∨
      q % 32768 = 27305 ∨
      q % 32768 = 27485 ∨
      q % 32768 = 27561 ∨
      q % 32768 = 27566 ∨
      q % 32768 = 27593 ∨
      q % 32768 = 27613 ∨
      q % 32768 = 27678 ∨
      q % 32768 = 27721 ∨
      q % 32768 = 27741 ∨
      q % 32768 = 27805 ∨
      q % 32768 = 27849 ∨
      q % 32768 = 28081 ∨
      q % 32768 = 28125 ∨
      q % 32768 = 28193) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P09_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 23582 ∨
      q % 32768 = 23625 ∨
      q % 32768 = 23645 ∨
      q % 32768 = 23709 ∨
      q % 32768 = 23753 ∨
      q % 32768 = 23985 ∨
      q % 32768 = 24029 ∨
      q % 32768 = 24097 ∨
      q % 32768 = 24137 ∨
      q % 32768 = 24233 ∨
      q % 32768 = 24241 ∨
      q % 32768 = 24541 ∨
      q % 32768 = 24606 ∨
      q % 32768 = 24649 ∨
      q % 32768 = 24669 ∨
      q % 32768 = 24777 ∨
      q % 32768 = 24921 ∨
      q % 32768 = 25009 ∨
      q % 32768 = 25053 ∨
      q % 32768 = 25161 ∨
      q % 32768 = 25257 ∨
      q % 32768 = 25437 ∨
      q % 32768 = 25513 ∨
      q % 32768 = 25518 ∨
      q % 32768 = 25545 ∨
      q % 32768 = 25565 ∨
      q % 32768 = 25630 ∨
      q % 32768 = 25673 ∨
      q % 32768 = 25693 ∨
      q % 32768 = 25757 ∨
      q % 32768 = 25801 ∨
      q % 32768 = 26033 ∨
      q % 32768 = 26077 ∨
      q % 32768 = 26145 ∨
      q % 32768 = 26185 ∨
      q % 32768 = 26281 ∨
      q % 32768 = 26289 ∨
      q % 32768 = 26589 ∨
      q % 32768 = 26654 ∨
      q % 32768 = 26697 ∨
      q % 32768 = 26717 ∨
      q % 32768 = 26825 ∨
      q % 32768 = 26969 ∨
      q % 32768 = 27057 ∨
      q % 32768 = 27101 ∨
      q % 32768 = 27209 ∨
      q % 32768 = 27305 ∨
      q % 32768 = 27485 ∨
      q % 32768 = 27561 ∨
      q % 32768 = 27566 ∨
      q % 32768 = 27593 ∨
      q % 32768 = 27613 ∨
      q % 32768 = 27678 ∨
      q % 32768 = 27721 ∨
      q % 32768 = 27741 ∨
      q % 32768 = 27805 ∨
      q % 32768 = 27849 ∨
      q % 32768 = 28081 ∨
      q % 32768 = 28125 ∨
      q % 32768 = 28193) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P09_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P09_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 23582 ∨
      q % 32768 = 23625 ∨
      q % 32768 = 23645 ∨
      q % 32768 = 23709 ∨
      q % 32768 = 23753 ∨
      q % 32768 = 23985 ∨
      q % 32768 = 24029 ∨
      q % 32768 = 24097 ∨
      q % 32768 = 24137 ∨
      q % 32768 = 24233 ∨
      q % 32768 = 24241 ∨
      q % 32768 = 24541 ∨
      q % 32768 = 24606 ∨
      q % 32768 = 24649 ∨
      q % 32768 = 24669 ∨
      q % 32768 = 24777 ∨
      q % 32768 = 24921 ∨
      q % 32768 = 25009 ∨
      q % 32768 = 25053 ∨
      q % 32768 = 25161 ∨
      q % 32768 = 25257 ∨
      q % 32768 = 25437 ∨
      q % 32768 = 25513 ∨
      q % 32768 = 25518 ∨
      q % 32768 = 25545 ∨
      q % 32768 = 25565 ∨
      q % 32768 = 25630 ∨
      q % 32768 = 25673 ∨
      q % 32768 = 25693 ∨
      q % 32768 = 25757 ∨
      q % 32768 = 25801 ∨
      q % 32768 = 26033 ∨
      q % 32768 = 26077 ∨
      q % 32768 = 26145 ∨
      q % 32768 = 26185 ∨
      q % 32768 = 26281 ∨
      q % 32768 = 26289 ∨
      q % 32768 = 26589 ∨
      q % 32768 = 26654 ∨
      q % 32768 = 26697 ∨
      q % 32768 = 26717 ∨
      q % 32768 = 26825 ∨
      q % 32768 = 26969 ∨
      q % 32768 = 27057 ∨
      q % 32768 = 27101 ∨
      q % 32768 = 27209 ∨
      q % 32768 = 27305 ∨
      q % 32768 = 27485 ∨
      q % 32768 = 27561 ∨
      q % 32768 = 27566 ∨
      q % 32768 = 27593 ∨
      q % 32768 = 27613 ∨
      q % 32768 = 27678 ∨
      q % 32768 = 27721 ∨
      q % 32768 = 27741 ∨
      q % 32768 = 27805 ∨
      q % 32768 = 27849 ∨
      q % 32768 = 28081 ∨
      q % 32768 = 28125 ∨
      q % 32768 = 28193) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P09_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P09
