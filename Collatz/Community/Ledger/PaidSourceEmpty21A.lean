import Mathlib
import Collatz.Community.Ledger.PaidSourceEmpty20
import Collatz.Community.Ledger.QBDirectMeeting21A
import Collatz.Community.Ledger.QBDirectMeeting21B
import Collatz.Community.Ledger.QBDirectMeeting21C
import Collatz.Community.Ledger.QBDirectMeeting21D
import Collatz.Community.Ledger.QBDirectMeeting21E
import Collatz.Community.Ledger.QBDirectMeeting21F
import Collatz.Community.Ledger.QBDirectMeeting21G
import Collatz.Community.Ledger.QBDirectMeeting21H

/-!
# Paid / Source-empty t = 21 assembly part A: 283 h-classes

lean-e, 2026-12-16. Part A of PaidSourceEmpty21 (566 h-classes
2u mod65536, u merged-by-21 mod32768; certificate n-45e992ac38,
completeness script-only). Consumer: PaidSourceEmpty21 final.
-/

namespace CollatzConjecture.PaidSourceEmpty21A

open CollatzConjecture.PaidSourceEmpty

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem merged21a_of_mod {h : ℕ}
    (hh : h % 65536 = 70 ∨
      h % 65536 = 178 ∨
      h % 65536 = 294 ∨
      h % 65536 = 530 ∨
      h % 65536 = 582 ∨
      h % 65536 = 668 ∨
      h % 65536 = 690 ∨
      h % 65536 = 834 ∨
      h % 65536 = 838 ∨
      h % 65536 = 982 ∨
      h % 65536 = 1042 ∨
      h % 65536 = 1158 ∨
      h % 65536 = 1212 ∨
      h % 65536 = 1504 ∨
      h % 65536 = 1602 ∨
      h % 65536 = 1714 ∨
      h % 65536 = 2118 ∨
      h % 65536 = 2226 ∨
      h % 65536 = 2686 ∨
      h % 65536 = 2750 ∨
      h % 65536 = 2930 ∨
      h % 65536 = 2936 ∨
      h % 65536 = 3198 ∨
      h % 65536 = 3270 ∨
      h % 65536 = 3576 ∨
      h % 65536 = 3602 ∨
      h % 65536 = 3762 ∨
      h % 65536 = 3960 ∨
      h % 65536 = 3996 ∨
      h % 65536 = 4102 ∨
      h % 65536 = 4122 ∨
      h % 65536 = 4166 ∨
      h % 65536 = 4274 ∨
      h % 65536 = 4406 ∨
      h % 65536 = 4478 ∨
      h % 65536 = 4546 ∨
      h % 65536 = 4678 ∨
      h % 65536 = 4680 ∨
      h % 65536 = 4786 ∨
      h % 65536 = 4984 ∨
      h % 65536 = 5042 ∨
      h % 65536 = 5138 ∨
      h % 65536 = 5308 ∨
      h % 65536 = 5810 ∨
      h % 65536 = 5914 ∨
      h % 65536 = 6214 ∨
      h % 65536 = 6296 ∨
      h % 65536 = 6322 ∨
      h % 65536 = 6424 ∨
      h % 65536 = 6594 ∨
      h % 65536 = 7004 ∨
      h % 65536 = 7068 ∨
      h % 65536 = 7544 ∨
      h % 65536 = 7606 ∨
      h % 65536 = 7648 ∨
      h % 65536 = 7672 ∨
      h % 65536 = 7698 ∨
      h % 65536 = 7700 ∨
      h % 65536 = 7708 ∨
      h % 65536 = 7750 ∨
      h % 65536 = 7756 ∨
      h % 65536 = 7962 ∨
      h % 65536 = 8056 ∨
      h % 65536 = 8092 ∨
      h % 65536 = 8118 ∨
      h % 65536 = 8146 ∨
      h % 65536 = 8198 ∨
      h % 65536 = 8262 ∨
      h % 65536 = 8370 ∨
      h % 65536 = 8468 ∨
      h % 65536 = 8642 ∨
      h % 65536 = 8722 ∨
      h % 65536 = 8774 ∨
      h % 65536 = 8882 ∨
      h % 65536 = 9030 ∨
      h % 65536 = 9052 ∨
      h % 65536 = 9116 ∨
      h % 65536 = 9170 ∨
      h % 65536 = 9766 ∨
      h % 65536 = 9798 ∨
      h % 65536 = 9906 ∨
      h % 65536 = 10054 ∨
      h % 65536 = 10194 ∨
      h % 65536 = 10310 ∨
      h % 65536 = 10418 ∨
      h % 65536 = 10534 ∨
      h % 65536 = 10556 ∨
      h % 65536 = 10642 ∨
      h % 65536 = 10770 ∨
      h % 65536 = 10802 ∨
      h % 65536 = 10932 ∨
      h % 65536 = 10950 ∨
      h % 65536 = 11128 ∨
      h % 65536 = 11186 ∨
      h % 65536 = 11342 ∨
      h % 65536 = 11446 ∨
      h % 65536 = 11462 ∨
      h % 65536 = 11676 ∨
      h % 65536 = 11744 ∨
      h % 65536 = 11794 ∨
      h % 65536 = 11804 ∨
      h % 65536 = 11954 ∨
      h % 65536 = 12152 ∨
      h % 65536 = 12188 ∨
      h % 65536 = 12294 ∨
      h % 65536 = 12358 ∨
      h % 65536 = 12418 ∨
      h % 65536 = 12466 ∨
      h % 65536 = 12564 ∨
      h % 65536 = 12620 ∨
      h % 65536 = 12670 ∨
      h % 65536 = 12690 ∨
      h % 65536 = 12870 ∨
      h % 65536 = 12872 ∨
      h % 65536 = 12978 ∨
      h % 65536 = 13094 ∨
      h % 65536 = 13204 ∨
      h % 65536 = 13234 ∨
      h % 65536 = 13818 ∨
      h % 65536 = 13890 ∨
      h % 65536 = 13900 ∨
      h % 65536 = 14290 ∨
      h % 65536 = 14406 ∨
      h % 65536 = 14514 ∨
      h % 65536 = 14520 ∨
      h % 65536 = 14630 ∨
      h % 65536 = 14786 ∨
      h % 65536 = 14790 ∨
      h % 65536 = 14866 ∨
      h % 65536 = 15174 ∨
      h % 65536 = 15196 ∨
      h % 65536 = 15260 ∨
      h % 65536 = 15542 ∨
      h % 65536 = 15634 ∨
      h % 65536 = 15666 ∨
      h % 65536 = 15840 ∨
      h % 65536 = 15868 ∨
      h % 65536 = 15870 ∨
      h % 65536 = 15890 ∨
      h % 65536 = 15942 ∨
      h % 65536 = 16248 ∨
      h % 65536 = 16284 ∨
      h % 65536 = 16338 ∨
      h % 65536 = 16454 ∨
      h % 65536 = 16562 ∨
      h % 65536 = 16850 ∨
      h % 65536 = 16914 ∨
      h % 65536 = 16966 ∨
      h % 65536 = 17074 ∨
      h % 65536 = 17100 ∨
      h % 65536 = 17222 ∨
      h % 65536 = 17272 ∨
      h % 65536 = 17362 ∨
      h % 65536 = 17372 ∨
      h % 65536 = 17426 ∨
      h % 65536 = 17494 ∨
      h % 65536 = 17510 ∨
      h % 65536 = 17596 ∨
      h % 65536 = 17958 ∨
      h % 65536 = 18202 ∨
      h % 65536 = 18386 ∨
      h % 65536 = 18502 ∨
      h % 65536 = 18610 ∨
      h % 65536 = 18726 ∨
      h % 65536 = 18886 ∨
      h % 65536 = 18962 ∨
      h % 65536 = 19270 ∨
      h % 65536 = 19320 ∨
      h % 65536 = 19534 ∨
      h % 65536 = 19582 ∨
      h % 65536 = 19782 ∨
      h % 65536 = 19960 ∨
      h % 65536 = 19986 ∨
      h % 65536 = 20044 ∨
      h % 65536 = 20146 ∨
      h % 65536 = 20344 ∨
      h % 65536 = 20380 ∨
      h % 65536 = 20550 ∨
      h % 65536 = 20658 ∨
      h % 65536 = 20930 ∨
      h % 65536 = 21062 ∨
      h % 65536 = 21170 ∨
      h % 65536 = 21340 ∨
      h % 65536 = 21368 ∨
      h % 65536 = 21404 ∨
      h % 65536 = 21426 ∨
      h % 65536 = 22086 ∨
      h % 65536 = 22146 ∨
      h % 65536 = 22162 ∨
      h % 65536 = 22194 ∨
      h % 65536 = 22298 ∨
      h % 65536 = 22450 ∨
      h % 65536 = 22460 ∨
      h % 65536 = 22598 ∨
      h % 65536 = 22642 ∨
      h % 65536 = 22706 ∨
      h % 65536 = 22712 ∨
      h % 65536 = 22930 ∨
      h % 65536 = 22978 ∨
      h % 65536 = 23132 ∨
      h % 65536 = 23346 ∨
      h % 65536 = 23388 ∨
      h % 65536 = 23452 ∨
      h % 65536 = 23548 ∨
      h % 65536 = 23678 ∨
      h % 65536 = 23740 ∨
      h % 65536 = 23858 ∨
      h % 65536 = 24060 ∨
      h % 65536 = 24082 ∨
      h % 65536 = 24092 ∨
      h % 65536 = 24134 ∨
      h % 65536 = 24140 ∨
      h % 65536 = 24440 ∨
      h % 65536 = 24476 ∨
      h % 65536 = 24530 ∨
      h % 65536 = 24582 ∨
      h % 65536 = 24646 ∨
      h % 65536 = 24696 ∨
      h % 65536 = 24754 ∨
      h % 65536 = 25106 ∨
      h % 65536 = 25158 ∨
      h % 65536 = 25266 ∨
      h % 65536 = 25410 ∨
      h % 65536 = 25414 ∨
      h % 65536 = 25436 ∨
      h % 65536 = 25464 ∨
      h % 65536 = 25490 ∨
      h % 65536 = 25500 ∨
      h % 65536 = 25734 ∨
      h % 65536 = 26104 ∨
      h % 65536 = 26178 ∨
      h % 65536 = 26182 ∨
      h % 65536 = 26394 ∨
      h % 65536 = 26694 ∨
      h % 65536 = 26802 ∨
      h % 65536 = 27026 ∨
      h % 65536 = 27186 ∨
      h % 65536 = 27512 ∨
      h % 65536 = 27570 ∨
      h % 65536 = 27830 ∨
      h % 65536 = 28128 ∨
      h % 65536 = 28178 ∨
      h % 65536 = 28236 ∨
      h % 65536 = 28338 ∨
      h % 65536 = 28536 ∨
      h % 65536 = 28572 ∨
      h % 65536 = 28742 ∨
      h % 65536 = 28828 ∨
      h % 65536 = 28850 ∨
      h % 65536 = 28948 ∨
      h % 65536 = 29254 ∨
      h % 65536 = 29304 ∨
      h % 65536 = 29362 ∨
      h % 65536 = 29446 ∨
      h % 65536 = 29532 ∨
      h % 65536 = 29596 ∨
      h % 65536 = 29618 ∨
      h % 65536 = 29714 ∨
      h % 65536 = 29884 ∨
      h % 65536 = 29906 ∨
      h % 65536 = 30236 ∨
      h % 65536 = 30274 ∨
      h % 65536 = 30354 ∨
      h % 65536 = 30674 ∨
      h % 65536 = 30790 ∨
      h % 65536 = 30898 ∨
      h % 65536 = 30996 ∨
      h % 65536 = 31006 ∨
      h % 65536 = 31014 ∨
      h % 65536 = 31122 ∨
      h % 65536 = 31170 ∨
      h % 65536 = 31174 ∨
      h % 65536 = 31250 ∨
      h % 65536 = 31282 ∨
      h % 65536 = 31324 ∨
      h % 65536 = 31558 ∨
      h % 65536 = 31580 ∨
      h % 65536 = 31644 ∨
      h % 65536 = 31666 ∨
      h % 65536 = 31684 ∨
      h % 65536 = 32120 ∨
      h % 65536 = 32178 ∨
      h % 65536 = 32194) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 147 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_147 _).1.trans
      (QBDirectMeeting21A.meet21_147 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 334 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_334 _).1.trans
      (QBDirectMeeting20A.meet20_334 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 417 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_417 _).1.trans
      (QBDirectMeeting21A.meet21_417 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 491 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_491 _).1.trans
      (QBDirectMeeting21A.meet21_491 _).2.symm
  · have hu' : h / 2 = 521 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_521 _).1.trans
      (QBDirectMeeting19A.meet19_521 _).2.symm
  · have hu' : h / 2 = 579 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_579 _).1.trans
      (QBDirectMeeting20A.meet20_579 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 752 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_752 _).1.trans
      (QBDirectMeeting21A.meet21_752 _).2.symm
  · have hu' : h / 2 = 801 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_801 _).1.trans
      (QBDirectMeeting21A.meet21_801 _).2.symm
  · have hu' : h / 2 = 857 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_857 _).1.trans
      (QBDirectMeeting20A.meet20_857 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 1343 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_1343 _).1.trans
      (QBDirectMeeting21A.meet21_1343 _).2.symm
  · have hu' : h / 2 = 1375 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_1375 _).1.trans
      (QBDirectMeeting21A.meet21_1375 _).2.symm
  · have hu' : h / 2 = 1465 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_1465 _).1.trans
      (QBDirectMeeting20A.meet20_1465 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 1599 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1599 _).1.trans
      (QBDirectMeeting19A.meet19_1599 _).2.symm
  · have hu' : h / 2 = 1635 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_1635 _).1.trans
      (QBDirectMeeting20A.meet20_1635 _).2.symm
  · have hu' : h / 2 = 1788 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1788 _).1.trans
      (QBDirectMeeting19A.meet19_1788 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 2051 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2051 _).1.trans
      (QBDirectMeeting21A.meet21_2051 _).2.symm
  · have hu' : h / 2 = 2061 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2061 _).1.trans
      (QBDirectMeeting20A.meet20_2061 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 2203 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2203 _).1.trans
      (QBDirectMeeting20A.meet20_2203 _).2.symm
  · have hu' : h / 2 = 2239 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2239 _).1.trans
      (QBDirectMeeting21A.meet21_2239 _).2.symm
  · have hu' : h / 2 = 2273 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2273 _).1.trans
      (QBDirectMeeting19A.meet19_2273 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 2340 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2340 _).1.trans
      (QBDirectMeeting21A.meet21_2340 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 2492 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2492 _).1.trans
      (QBDirectMeeting19A.meet19_2492 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 2569 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_2569 _).1.trans
      (QBDirectMeeting21A.meet21_2569 _).2.symm
  · have hu' : h / 2 = 2654 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_2654 _).1.trans
      (QBDirectMeeting20A.meet20_2654 _).2.symm
  · have hu' : h / 2 = 2905 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2905 _).1.trans
      (QBDirectMeeting19A.meet19_2905 _).2.symm
  · have hu' : h / 2 = 2957 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2957 _).1.trans
      (QBDirectMeeting19A.meet19_2957 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 3148 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3148 _).1.trans
      (QBDirectMeeting21A.meet21_3148 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 3212 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3212 _).1.trans
      (QBDirectMeeting21A.meet21_3212 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 3772 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3772 _).1.trans
      (QBDirectMeeting20A.meet20_3772 _).2.symm
  · have hu' : h / 2 = 3803 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3803 _).1.trans
      (QBDirectMeeting21A.meet21_3803 _).2.symm
  · have hu' : h / 2 = 3824 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21A.meet21_3824 _).1.trans
      (QBDirectMeeting21A.meet21_3824 _).2.symm
  · have hu' : h / 2 = 3836 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3836 _).1.trans
      (QBDirectMeeting20A.meet20_3836 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 3850 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_3850 _).1.trans
      (QBDirectMeeting20A.meet20_3850 _).2.symm
  · have hu' : h / 2 = 3854 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_3854 _).1.trans
      (QBDirectMeeting19A.meet19_3854 _).2.symm
  · have hu' : h / 2 = 3875 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3875 _).1.trans
      (QBDirectMeeting18.meet18_3875 _).2.symm
  · have hu' : h / 2 = 3878 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_3878 _).1.trans
      (QBDirectMeeting19A.meet19_3878 _).2.symm
  · have hu' : h / 2 = 3981 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_3981 _).1.trans
      (QBDirectMeeting21B.meet21_3981 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 4059 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_4059 _).1.trans
      (QBDirectMeeting21B.meet21_4059 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm
  · have hu' : h / 2 = 4099 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4099 _).1.trans
      (QBDirectMeeting19A.meet19_4099 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 4234 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4234 _).1.trans
      (QBDirectMeeting20A.meet20_4234 _).2.symm
  · have hu' : h / 2 = 4321 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4321 _).1.trans
      (QBDirectMeeting20A.meet20_4321 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 4526 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4526 _).1.trans
      (QBDirectMeeting19A.meet19_4526 _).2.symm
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
  · have hu' : h / 2 = 4585 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4585 _).1.trans
      (QBDirectMeeting20A.meet20_4585 _).2.symm
  · have hu' : h / 2 = 4883 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20A.meet20_4883 _).1.trans
      (QBDirectMeeting20A.meet20_4883 _).2.symm
  · have hu' : h / 2 = 4899 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_4899 _).1.trans
      (QBDirectMeeting19B.meet19_4899 _).2.symm
  · have hu' : h / 2 = 4953 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_4953 _).1.trans
      (QBDirectMeeting21B.meet21_4953 _).2.symm
  · have hu' : h / 2 = 5027 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5027 _).1.trans
      (QBDirectMeeting20B.meet20_5027 _).2.symm
  · have hu' : h / 2 = 5097 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5097 _).1.trans
      (QBDirectMeeting21B.meet21_5097 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 5267 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5267 _).1.trans
      (QBDirectMeeting20B.meet20_5267 _).2.symm
  · have hu' : h / 2 = 5278 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5278 _).1.trans
      (QBDirectMeeting21B.meet21_5278 _).2.symm
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
  · have hu' : h / 2 = 5385 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5385 _).1.trans
      (QBDirectMeeting21B.meet21_5385 _).2.symm
  · have hu' : h / 2 = 5401 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5401 _).1.trans
      (QBDirectMeeting19B.meet19_5401 _).2.symm
  · have hu' : h / 2 = 5466 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5466 _).1.trans
      (QBDirectMeeting21B.meet21_5466 _).2.symm
  · have hu' : h / 2 = 5475 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5475 _).1.trans
      (QBDirectMeeting21B.meet21_5475 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 5593 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5593 _).1.trans
      (QBDirectMeeting19B.meet19_5593 _).2.symm
  · have hu' : h / 2 = 5671 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5671 _).1.trans
      (QBDirectMeeting20B.meet20_5671 _).2.symm
  · have hu' : h / 2 = 5723 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5723 _).1.trans
      (QBDirectMeeting19B.meet19_5723 _).2.symm
  · have hu' : h / 2 = 5731 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_5731 _).1.trans
      (QBDirectMeeting21B.meet21_5731 _).2.symm
  · have hu' : h / 2 = 5838 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5838 _).1.trans
      (QBDirectMeeting20B.meet20_5838 _).2.symm
  · have hu' : h / 2 = 5872 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5872 _).1.trans
      (QBDirectMeeting19B.meet19_5872 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 5902 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5902 _).1.trans
      (QBDirectMeeting20B.meet20_5902 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 6147 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6147 _).1.trans
      (QBDirectMeeting20B.meet20_6147 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 6209 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6209 _).1.trans
      (QBDirectMeeting20B.meet20_6209 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 6282 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6282 _).1.trans
      (QBDirectMeeting19B.meet19_6282 _).2.symm
  · have hu' : h / 2 = 6310 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6310 _).1.trans
      (QBDirectMeeting20B.meet20_6310 _).2.symm
  · have hu' : h / 2 = 6335 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6335 _).1.trans
      (QBDirectMeeting20B.meet20_6335 _).2.symm
  · have hu' : h / 2 = 6345 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6345 _).1.trans
      (QBDirectMeeting21B.meet21_6345 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 6436 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_6436 _).1.trans
      (QBDirectMeeting20B.meet20_6436 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 6547 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6547 _).1.trans
      (QBDirectMeeting21B.meet21_6547 _).2.symm
  · have hu' : h / 2 = 6602 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6602 _).1.trans
      (QBDirectMeeting21B.meet21_6602 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 6909 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6909 _).1.trans
      (QBDirectMeeting21B.meet21_6909 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 6950 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_6950 _).1.trans
      (QBDirectMeeting21B.meet21_6950 _).2.symm
  · have hu' : h / 2 = 7145 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7145 _).1.trans
      (QBDirectMeeting19B.meet19_7145 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 7260 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21B.meet21_7260 _).1.trans
      (QBDirectMeeting21B.meet21_7260 _).2.symm
  · have hu' : h / 2 = 7315 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7315 _).1.trans
      (QBDirectMeeting19B.meet19_7315 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 7395 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7395 _).1.trans
      (QBDirectMeeting19B.meet19_7395 _).2.symm
  · have hu' : h / 2 = 7433 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7433 _).1.trans
      (QBDirectMeeting19B.meet19_7433 _).2.symm
  · have hu' : h / 2 = 7587 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7587 _).1.trans
      (QBDirectMeeting19B.meet19_7587 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 7771 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7771 _).1.trans
      (QBDirectMeeting20B.meet20_7771 _).2.symm
  · have hu' : h / 2 = 7817 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7817 _).1.trans
      (QBDirectMeeting20B.meet20_7817 _).2.symm
  · have hu' : h / 2 = 7833 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7833 _).1.trans
      (QBDirectMeeting20B.meet20_7833 _).2.symm
  · have hu' : h / 2 = 7920 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7920 _).1.trans
      (QBDirectMeeting20B.meet20_7920 _).2.symm
  · have hu' : h / 2 = 7934 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_7934 _).1.trans
      (QBDirectMeeting20B.meet20_7934 _).2.symm
  · have hu' : h / 2 = 7935 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_7935 _).1.trans
      (QBDirectMeeting21C.meet21_7935 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 3875 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3875 _).1.trans
      (QBDirectMeeting18.meet18_3875 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 8425 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8425 _).1.trans
      (QBDirectMeeting21C.meet21_8425 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 8550 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8550 _).1.trans
      (QBDirectMeeting20C.meet20_8550 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 8636 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8636 _).1.trans
      (QBDirectMeeting20C.meet20_8636 _).2.symm
  · have hu' : h / 2 = 8681 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8681 _).1.trans
      (QBDirectMeeting21C.meet21_8681 _).2.symm
  · have hu' : h / 2 = 8686 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8686 _).1.trans
      (QBDirectMeeting21C.meet21_8686 _).2.symm
  · have hu' : h / 2 = 521 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_521 _).1.trans
      (QBDirectMeeting19A.meet19_521 _).2.symm
  · have hu' : h / 2 = 8747 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_8747 _).1.trans
      (QBDirectMeeting20C.meet20_8747 _).2.symm
  · have hu' : h / 2 = 8755 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8755 _).1.trans
      (QBDirectMeeting21C.meet21_8755 _).2.symm
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
  · have hu' : h / 2 = 8979 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_8979 _).1.trans
      (QBDirectMeeting21C.meet21_8979 _).2.symm
  · have hu' : h / 2 = 9101 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9101 _).1.trans
      (QBDirectMeeting20C.meet20_9101 _).2.symm
  · have hu' : h / 2 = 9193 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9193 _).1.trans
      (QBDirectMeeting20C.meet20_9193 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 9363 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_9363 _).1.trans
      (QBDirectMeeting21C.meet21_9363 _).2.symm
  · have hu' : h / 2 = 9443 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9443 _).1.trans
      (QBDirectMeeting20C.meet20_9443 _).2.symm
  · have hu' : h / 2 = 9481 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9481 _).1.trans
      (QBDirectMeeting20C.meet20_9481 _).2.symm
  · have hu' : h / 2 = 9635 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_9635 _).1.trans
      (QBDirectMeeting20C.meet20_9635 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 9767 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_9767 _).1.trans
      (QBDirectMeeting21C.meet21_9767 _).2.symm
  · have hu' : h / 2 = 1599 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1599 _).1.trans
      (QBDirectMeeting19A.meet19_1599 _).2.symm
  · have hu' : h / 2 = 9891 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_9891 _).1.trans
      (QBDirectMeeting21C.meet21_9891 _).2.symm
  · have hu' : h / 2 = 1788 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1788 _).1.trans
      (QBDirectMeeting19A.meet19_1788 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 10022 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_10022 _).1.trans
      (QBDirectMeeting21C.meet21_10022 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 2273 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2273 _).1.trans
      (QBDirectMeeting19A.meet19_2273 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 10670 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_10670 _).1.trans
      (QBDirectMeeting20C.meet20_10670 _).2.symm
  · have hu' : h / 2 = 2492 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2492 _).1.trans
      (QBDirectMeeting19A.meet19_2492 _).2.symm
  · have hu' : h / 2 = 10702 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_10702 _).1.trans
      (QBDirectMeeting20C.meet20_10702 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 11043 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11043 _).1.trans
      (QBDirectMeeting20C.meet20_11043 _).2.symm
  · have hu' : h / 2 = 11073 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11073 _).1.trans
      (QBDirectMeeting21C.meet21_11073 _).2.symm
  · have hu' : h / 2 = 11081 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11081 _).1.trans
      (QBDirectMeeting20C.meet20_11081 _).2.symm
  · have hu' : h / 2 = 2905 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2905 _).1.trans
      (QBDirectMeeting19A.meet19_2905 _).2.symm
  · have hu' : h / 2 = 2957 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_2957 _).1.trans
      (QBDirectMeeting19A.meet19_2957 _).2.symm
  · have hu' : h / 2 = 11225 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11225 _).1.trans
      (QBDirectMeeting20C.meet20_11225 _).2.symm
  · have hu' : h / 2 = 11230 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11230 _).1.trans
      (QBDirectMeeting20C.meet20_11230 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 11321 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20C.meet20_11321 _).1.trans
      (QBDirectMeeting20C.meet20_11321 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 11356 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11356 _).1.trans
      (QBDirectMeeting20D.meet20_11356 _).2.symm
  · have hu' : h / 2 = 11465 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11465 _).1.trans
      (QBDirectMeeting20D.meet20_11465 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 11566 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11566 _).1.trans
      (QBDirectMeeting21C.meet21_11566 _).2.symm
  · have hu' : h / 2 = 11673 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11673 _).1.trans
      (QBDirectMeeting21C.meet21_11673 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 11774 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11774 _).1.trans
      (QBDirectMeeting21C.meet21_11774 _).2.symm
  · have hu' : h / 2 = 11839 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11839 _).1.trans
      (QBDirectMeeting20D.meet20_11839 _).2.symm
  · have hu' : h / 2 = 11870 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21C.meet21_11870 _).1.trans
      (QBDirectMeeting21C.meet21_11870 _).2.symm
  · have hu' : h / 2 = 11929 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_11929 _).1.trans
      (QBDirectMeeting21D.meet21_11929 _).2.symm
  · have hu' : h / 2 = 12030 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12030 _).1.trans
      (QBDirectMeeting21D.meet21_12030 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 3854 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_3854 _).1.trans
      (QBDirectMeeting19A.meet19_3854 _).2.symm
  · have hu' : h / 2 = 3875 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3875 _).1.trans
      (QBDirectMeeting18.meet18_3875 _).2.symm
  · have hu' : h / 2 = 3878 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_3878 _).1.trans
      (QBDirectMeeting19A.meet19_3878 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm
  · have hu' : h / 2 = 4099 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4099 _).1.trans
      (QBDirectMeeting19A.meet19_4099 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 12348 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12348 _).1.trans
      (QBDirectMeeting21D.meet21_12348 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 265 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_265 _).1.trans
      (QBDirectMeeting18.meet18_265 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 12705 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_12705 _).1.trans
      (QBDirectMeeting20D.meet20_12705 _).2.symm
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
  · have hu' : h / 2 = 4526 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4526 _).1.trans
      (QBDirectMeeting19A.meet19_4526 _).2.symm
  · have hu' : h / 2 = 12732 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12732 _).1.trans
      (QBDirectMeeting21D.meet21_12732 _).2.symm
  · have hu' : h / 2 = 12745 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12745 _).1.trans
      (QBDirectMeeting21D.meet21_12745 _).2.symm
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
  · have hu' : h / 2 = 12867 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_12867 _).1.trans
      (QBDirectMeeting21D.meet21_12867 _).2.symm
  · have hu' : h / 2 = 13052 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_13052 _).1.trans
      (QBDirectMeeting21D.meet21_13052 _).2.symm
  · have hu' : h / 2 = 13089 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_13089 _).1.trans
      (QBDirectMeeting20D.meet20_13089 _).2.symm
  · have hu' : h / 2 = 4899 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_4899 _).1.trans
      (QBDirectMeeting19B.meet19_4899 _).2.symm
  · have hu' : h / 2 = 13197 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_13197 _).1.trans
      (QBDirectMeeting21D.meet21_13197 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 5321 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5321 _).1.trans
      (QBDirectMeeting19B.meet19_5321 _).2.symm
  · have hu' : h / 2 = 5401 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5401 _).1.trans
      (QBDirectMeeting19B.meet19_5401 _).2.symm
  · have hu' : h / 2 = 1468 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1468 _).1.trans
      (QBDirectMeeting18.meet18_1468 _).2.symm
  · have hu' : h / 2 = 5593 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5593 _).1.trans
      (QBDirectMeeting19B.meet19_5593 _).2.symm
  · have hu' : h / 2 = 5723 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5723 _).1.trans
      (QBDirectMeeting19B.meet19_5723 _).2.symm
  · have hu' : h / 2 = 5872 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_5872 _).1.trans
      (QBDirectMeeting19B.meet19_5872 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 14118 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14118 _).1.trans
      (QBDirectMeeting20D.meet20_14118 _).2.symm
  · have hu' : h / 2 = 1881 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_1881 _).1.trans
      (QBDirectMeeting18.meet18_1881 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 14414 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14414 _).1.trans
      (QBDirectMeeting21D.meet21_14414 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 6282 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6282 _).1.trans
      (QBDirectMeeting19B.meet19_6282 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 14652 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14652 _).1.trans
      (QBDirectMeeting20D.meet20_14652 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 14723 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14723 _).1.trans
      (QBDirectMeeting20D.meet20_14723 _).2.symm
  · have hu' : h / 2 = 14766 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14766 _).1.trans
      (QBDirectMeeting21D.meet21_14766 _).2.symm
  · have hu' : h / 2 = 14798 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14798 _).1.trans
      (QBDirectMeeting21D.meet21_14798 _).2.symm
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 14857 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_14857 _).1.trans
      (QBDirectMeeting20D.meet20_14857 _).2.symm
  · have hu' : h / 2 = 14942 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14942 _).1.trans
      (QBDirectMeeting21D.meet21_14942 _).2.symm
  · have hu' : h / 2 = 14953 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_14953 _).1.trans
      (QBDirectMeeting21D.meet21_14953 _).2.symm
  · have hu' : h / 2 = 15118 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_15118 _).1.trans
      (QBDirectMeeting21D.meet21_15118 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
  · have hu' : h / 2 = 15177 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21D.meet21_15177 _).1.trans
      (QBDirectMeeting21D.meet21_15177 _).2.symm
  · have hu' : h / 2 = 7145 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7145 _).1.trans
      (QBDirectMeeting19B.meet19_7145 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 15498 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15498 _).1.trans
      (QBDirectMeeting21E.meet21_15498 _).2.symm
  · have hu' : h / 2 = 15503 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15503 _).1.trans
      (QBDirectMeeting21E.meet21_15503 _).2.symm
  · have hu' : h / 2 = 7315 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7315 _).1.trans
      (QBDirectMeeting19B.meet19_7315 _).2.symm
  · have hu' : h / 2 = 15561 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15561 _).1.trans
      (QBDirectMeeting21E.meet21_15561 _).2.symm
  · have hu' : h / 2 = 3297 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3297 _).1.trans
      (QBDirectMeeting18.meet18_3297 _).2.symm
  · have hu' : h / 2 = 7395 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7395 _).1.trans
      (QBDirectMeeting19B.meet19_7395 _).2.symm
  · have hu' : h / 2 = 7433 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7433 _).1.trans
      (QBDirectMeeting19B.meet19_7433 _).2.symm
  · have hu' : h / 2 = 15641 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_15641 _).1.trans
      (QBDirectMeeting20D.meet20_15641 _).2.symm
  · have hu' : h / 2 = 15662 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_15662 _).1.trans
      (QBDirectMeeting20D.meet20_15662 _).2.symm
  · have hu' : h / 2 = 7587 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_7587 _).1.trans
      (QBDirectMeeting19B.meet19_7587 _).2.symm
  · have hu' : h / 2 = 3502 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3502 _).1.trans
      (QBDirectMeeting18.meet18_3502 _).2.symm
  · have hu' : h / 2 = 3534 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_3534 _).1.trans
      (QBDirectMeeting18.meet18_3534 _).2.symm
  · have hu' : h / 2 = 15833 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_15833 _).1.trans
      (QBDirectMeeting20D.meet20_15833 _).2.symm
  · have hu' : h / 2 = 15842 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_15842 _).1.trans
      (QBDirectMeeting21E.meet21_15842 _).2.symm
  · have hu' : h / 2 = 16060 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16060 _).1.trans
      (QBDirectMeeting21E.meet21_16060 _).2.symm
  · have hu' : h / 2 = 16089 + 32768 * (h / 2 / 32768) := by omega
    refine ⟨21, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting21E.meet21_16089 _).1.trans
      (QBDirectMeeting21E.meet21_16089 _).2.symm
  · have hu' : h / 2 = 16097 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16097 _).1.trans
      (QBDirectMeeting20D.meet20_16097 _).2.symm

end CollatzConjecture.PaidSourceEmpty21A
