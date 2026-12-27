import Mathlib
import Collatz.Community.Ledger.PaidSourceEmpty19
import Collatz.Community.Ledger.QBDirectMeeting20A
import Collatz.Community.Ledger.QBDirectMeeting20B
import Collatz.Community.Ledger.QBDirectMeeting20C
import Collatz.Community.Ledger.QBDirectMeeting20D

/-!
# Paid / Source-empty bridge at t = 20: 223 h-classes mod 32768

lean-e, 2026-12-16. Extension of PaidSourceEmpty19: for h in the 223
classes 2 * u mod 32768 with u a merged-by-20 class mod 16384
(164 t<=19 lifts, 59 new exactly-20 via QBDirectMeeting20A-D),
parent 82 + 288h = 82 + 576 * (h / 2) is Merged, hence h is Paid
for every W and not Source for any L. Direct-meeting classes never
enter Source/Remaining', correcting Source-coverage accounting
toward open_steps_iff_outside. Certificate n-3d8fd8764c.
General Q(B) and S cover open.
-/

namespace CollatzConjecture.PaidSourceEmpty20

open CollatzConjecture.PaidSourceEmpty

set_option maxHeartbeats 6400000 in
theorem merged20_of_mod {h : ℕ}
    (hh : h % 32768 = 70 ∨
      h % 32768 = 178 ∨
      h % 32768 = 530 ∨
      h % 32768 = 582 ∨
      h % 32768 = 668 ∨
      h % 32768 = 690 ∨
      h % 32768 = 838 ∨
      h % 32768 = 1042 ∨
      h % 32768 = 1158 ∨
      h % 32768 = 1212 ∨
      h % 32768 = 1714 ∨
      h % 32768 = 2118 ∨
      h % 32768 = 2226 ∨
      h % 32768 = 2930 ∨
      h % 32768 = 2936 ∨
      h % 32768 = 3198 ∨
      h % 32768 = 3270 ∨
      h % 32768 = 3576 ∨
      h % 32768 = 3602 ∨
      h % 32768 = 3762 ∨
      h % 32768 = 3960 ∨
      h % 32768 = 3996 ∨
      h % 32768 = 4122 ∨
      h % 32768 = 4166 ∨
      h % 32768 = 4274 ∨
      h % 32768 = 4406 ∨
      h % 32768 = 4546 ∨
      h % 32768 = 4678 ∨
      h % 32768 = 4786 ∨
      h % 32768 = 4984 ∨
      h % 32768 = 5042 ∨
      h % 32768 = 5308 ∨
      h % 32768 = 5810 ∨
      h % 32768 = 5914 ∨
      h % 32768 = 6214 ∨
      h % 32768 = 6322 ∨
      h % 32768 = 6594 ∨
      h % 32768 = 7004 ∨
      h % 32768 = 7068 ∨
      h % 32768 = 7544 ∨
      h % 32768 = 7672 ∨
      h % 32768 = 7698 ∨
      h % 32768 = 7700 ∨
      h % 32768 = 7708 ∨
      h % 32768 = 7750 ∨
      h % 32768 = 7756 ∨
      h % 32768 = 8056 ∨
      h % 32768 = 8092 ∨
      h % 32768 = 8146 ∨
      h % 32768 = 8198 ∨
      h % 32768 = 8262 ∨
      h % 32768 = 8370 ∨
      h % 32768 = 8468 ∨
      h % 32768 = 8642 ∨
      h % 32768 = 8722 ∨
      h % 32768 = 8774 ∨
      h % 32768 = 8882 ∨
      h % 32768 = 9030 ∨
      h % 32768 = 9052 ∨
      h % 32768 = 9116 ∨
      h % 32768 = 9170 ∨
      h % 32768 = 9766 ∨
      h % 32768 = 9798 ∨
      h % 32768 = 10054 ∨
      h % 32768 = 10310 ∨
      h % 32768 = 10418 ∨
      h % 32768 = 10534 ∨
      h % 32768 = 10642 ∨
      h % 32768 = 10802 ∨
      h % 32768 = 11128 ∨
      h % 32768 = 11186 ∨
      h % 32768 = 11342 ∨
      h % 32768 = 11446 ∨
      h % 32768 = 11676 ∨
      h % 32768 = 11744 ∨
      h % 32768 = 11794 ∨
      h % 32768 = 11804 ∨
      h % 32768 = 11954 ∨
      h % 32768 = 12152 ∨
      h % 32768 = 12188 ∨
      h % 32768 = 12294 ∨
      h % 32768 = 12358 ∨
      h % 32768 = 12418 ∨
      h % 32768 = 12466 ∨
      h % 32768 = 12564 ∨
      h % 32768 = 12620 ∨
      h % 32768 = 12670 ∨
      h % 32768 = 12870 ∨
      h % 32768 = 12872 ∨
      h % 32768 = 12978 ∨
      h % 32768 = 13234 ∨
      h % 32768 = 13890 ∨
      h % 32768 = 14290 ∨
      h % 32768 = 14406 ∨
      h % 32768 = 14514 ∨
      h % 32768 = 14630 ∨
      h % 32768 = 14786 ∨
      h % 32768 = 14790 ∨
      h % 32768 = 14866 ∨
      h % 32768 = 15174 ∨
      h % 32768 = 15196 ∨
      h % 32768 = 15260 ∨
      h % 32768 = 15542 ∨
      h % 32768 = 15634 ∨
      h % 32768 = 15666 ∨
      h % 32768 = 15840 ∨
      h % 32768 = 15868 ∨
      h % 32768 = 15890 ∨
      h % 32768 = 15942 ∨
      h % 32768 = 16248 ∨
      h % 32768 = 16284 ∨
      h % 32768 = 16338 ∨
      h % 32768 = 16454 ∨
      h % 32768 = 16562 ∨
      h % 32768 = 16914 ∨
      h % 32768 = 16966 ∨
      h % 32768 = 17074 ∨
      h % 32768 = 17100 ∨
      h % 32768 = 17222 ∨
      h % 32768 = 17272 ∨
      h % 32768 = 17426 ∨
      h % 32768 = 17494 ∨
      h % 32768 = 17596 ∨
      h % 32768 = 18202 ∨
      h % 32768 = 18386 ∨
      h % 32768 = 18502 ∨
      h % 32768 = 18610 ∨
      h % 32768 = 18886 ∨
      h % 32768 = 18962 ∨
      h % 32768 = 19270 ∨
      h % 32768 = 19320 ∨
      h % 32768 = 19582 ∨
      h % 32768 = 19960 ∨
      h % 32768 = 19986 ∨
      h % 32768 = 20146 ∨
      h % 32768 = 20344 ∨
      h % 32768 = 20380 ∨
      h % 32768 = 20550 ∨
      h % 32768 = 20658 ∨
      h % 32768 = 20930 ∨
      h % 32768 = 21062 ∨
      h % 32768 = 21170 ∨
      h % 32768 = 21340 ∨
      h % 32768 = 21368 ∨
      h % 32768 = 21404 ∨
      h % 32768 = 21426 ∨
      h % 32768 = 22086 ∨
      h % 32768 = 22162 ∨
      h % 32768 = 22194 ∨
      h % 32768 = 22298 ∨
      h % 32768 = 22450 ∨
      h % 32768 = 22460 ∨
      h % 32768 = 22598 ∨
      h % 32768 = 22642 ∨
      h % 32768 = 22706 ∨
      h % 32768 = 22712 ∨
      h % 32768 = 22930 ∨
      h % 32768 = 22978 ∨
      h % 32768 = 23388 ∨
      h % 32768 = 23452 ∨
      h % 32768 = 23678 ∨
      h % 32768 = 24082 ∨
      h % 32768 = 24092 ∨
      h % 32768 = 24134 ∨
      h % 32768 = 24140 ∨
      h % 32768 = 24440 ∨
      h % 32768 = 24476 ∨
      h % 32768 = 24530 ∨
      h % 32768 = 24582 ∨
      h % 32768 = 24646 ∨
      h % 32768 = 24754 ∨
      h % 32768 = 25106 ∨
      h % 32768 = 25158 ∨
      h % 32768 = 25266 ∨
      h % 32768 = 25410 ∨
      h % 32768 = 25414 ∨
      h % 32768 = 25436 ∨
      h % 32768 = 25500 ∨
      h % 32768 = 26178 ∨
      h % 32768 = 26182 ∨
      h % 32768 = 26694 ∨
      h % 32768 = 26802 ∨
      h % 32768 = 27026 ∨
      h % 32768 = 27186 ∨
      h % 32768 = 27512 ∨
      h % 32768 = 27570 ∨
      h % 32768 = 27830 ∨
      h % 32768 = 28128 ∨
      h % 32768 = 28178 ∨
      h % 32768 = 28236 ∨
      h % 32768 = 28338 ∨
      h % 32768 = 28536 ∨
      h % 32768 = 28572 ∨
      h % 32768 = 28742 ∨
      h % 32768 = 28850 ∨
      h % 32768 = 28948 ∨
      h % 32768 = 29254 ∨
      h % 32768 = 29304 ∨
      h % 32768 = 29362 ∨
      h % 32768 = 29446 ∨
      h % 32768 = 29618 ∨
      h % 32768 = 29714 ∨
      h % 32768 = 30274 ∨
      h % 32768 = 30674 ∨
      h % 32768 = 30790 ∨
      h % 32768 = 30898 ∨
      h % 32768 = 31014 ∨
      h % 32768 = 31170 ∨
      h % 32768 = 31174 ∨
      h % 32768 = 31250 ∨
      h % 32768 = 31282 ∨
      h % 32768 = 31324 ∨
      h % 32768 = 31558 ∨
      h % 32768 = 31580 ∨
      h % 32768 = 31644 ∨
      h % 32768 = 31666 ∨
      h % 32768 = 32194 ∨
      h % 32768 = 32274 ∨
      h % 32768 = 32326 ∨
      h % 32768 = 32632 ∨
      h % 32768 = 32668 ∨
      h % 32768 = 32694 ∨
      h % 32768 = 32722) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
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
  · have hu' : h / 2 = 419 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_419 _).1.trans
      (QBDirectMeeting18.meet18_419 _).2.symm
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
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    refine ⟨17, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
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
  · have hu' : h / 2 = 5027 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20B.meet20_5027 _).1.trans
      (QBDirectMeeting20B.meet20_5027 _).2.symm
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
  · have hu' : h / 2 = 2521 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_2521 _).1.trans
      (QBDirectMeeting18.meet18_2521 _).2.symm
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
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
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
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
  · have hu' : h / 2 = 1599 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_1599 _).1.trans
      (QBDirectMeeting19A.meet19_1599 _).2.symm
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
  · have hu' : h / 2 = 11839 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_11839 _).1.trans
      (QBDirectMeeting20D.meet20_11839 _).2.symm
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
  · have hu' : h / 2 = 4558 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_4558 _).1.trans
      (QBDirectMeeting19A.meet19_4558 _).2.symm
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
  · have hu' : h / 2 = 6945 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19B.meet19_6945 _).1.trans
      (QBDirectMeeting19B.meet19_6945 _).2.symm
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
  · have hu' : h / 2 = 16097 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16097 _).1.trans
      (QBDirectMeeting20D.meet20_16097 _).2.symm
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
  · have hu' : h / 2 = 16347 + 16384 * (h / 2 / 16384) := by omega
    refine ⟨20, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting20D.meet20_16347 _).1.trans
      (QBDirectMeeting20D.meet20_16347 _).2.symm
  · have hu' : h / 2 = 4073 + 4096 * (h / 2 / 4096) := by omega
    refine ⟨18, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting18.meet18_4073 _).1.trans
      (QBDirectMeeting18.meet18_4073 _).2.symm

theorem paid20_of_mod (W : ℕ → ℕ) {h : ℕ}
    (hh : h % 32768 = 70 ∨
      h % 32768 = 178 ∨
      h % 32768 = 530 ∨
      h % 32768 = 582 ∨
      h % 32768 = 668 ∨
      h % 32768 = 690 ∨
      h % 32768 = 838 ∨
      h % 32768 = 1042 ∨
      h % 32768 = 1158 ∨
      h % 32768 = 1212 ∨
      h % 32768 = 1714 ∨
      h % 32768 = 2118 ∨
      h % 32768 = 2226 ∨
      h % 32768 = 2930 ∨
      h % 32768 = 2936 ∨
      h % 32768 = 3198 ∨
      h % 32768 = 3270 ∨
      h % 32768 = 3576 ∨
      h % 32768 = 3602 ∨
      h % 32768 = 3762 ∨
      h % 32768 = 3960 ∨
      h % 32768 = 3996 ∨
      h % 32768 = 4122 ∨
      h % 32768 = 4166 ∨
      h % 32768 = 4274 ∨
      h % 32768 = 4406 ∨
      h % 32768 = 4546 ∨
      h % 32768 = 4678 ∨
      h % 32768 = 4786 ∨
      h % 32768 = 4984 ∨
      h % 32768 = 5042 ∨
      h % 32768 = 5308 ∨
      h % 32768 = 5810 ∨
      h % 32768 = 5914 ∨
      h % 32768 = 6214 ∨
      h % 32768 = 6322 ∨
      h % 32768 = 6594 ∨
      h % 32768 = 7004 ∨
      h % 32768 = 7068 ∨
      h % 32768 = 7544 ∨
      h % 32768 = 7672 ∨
      h % 32768 = 7698 ∨
      h % 32768 = 7700 ∨
      h % 32768 = 7708 ∨
      h % 32768 = 7750 ∨
      h % 32768 = 7756 ∨
      h % 32768 = 8056 ∨
      h % 32768 = 8092 ∨
      h % 32768 = 8146 ∨
      h % 32768 = 8198 ∨
      h % 32768 = 8262 ∨
      h % 32768 = 8370 ∨
      h % 32768 = 8468 ∨
      h % 32768 = 8642 ∨
      h % 32768 = 8722 ∨
      h % 32768 = 8774 ∨
      h % 32768 = 8882 ∨
      h % 32768 = 9030 ∨
      h % 32768 = 9052 ∨
      h % 32768 = 9116 ∨
      h % 32768 = 9170 ∨
      h % 32768 = 9766 ∨
      h % 32768 = 9798 ∨
      h % 32768 = 10054 ∨
      h % 32768 = 10310 ∨
      h % 32768 = 10418 ∨
      h % 32768 = 10534 ∨
      h % 32768 = 10642 ∨
      h % 32768 = 10802 ∨
      h % 32768 = 11128 ∨
      h % 32768 = 11186 ∨
      h % 32768 = 11342 ∨
      h % 32768 = 11446 ∨
      h % 32768 = 11676 ∨
      h % 32768 = 11744 ∨
      h % 32768 = 11794 ∨
      h % 32768 = 11804 ∨
      h % 32768 = 11954 ∨
      h % 32768 = 12152 ∨
      h % 32768 = 12188 ∨
      h % 32768 = 12294 ∨
      h % 32768 = 12358 ∨
      h % 32768 = 12418 ∨
      h % 32768 = 12466 ∨
      h % 32768 = 12564 ∨
      h % 32768 = 12620 ∨
      h % 32768 = 12670 ∨
      h % 32768 = 12870 ∨
      h % 32768 = 12872 ∨
      h % 32768 = 12978 ∨
      h % 32768 = 13234 ∨
      h % 32768 = 13890 ∨
      h % 32768 = 14290 ∨
      h % 32768 = 14406 ∨
      h % 32768 = 14514 ∨
      h % 32768 = 14630 ∨
      h % 32768 = 14786 ∨
      h % 32768 = 14790 ∨
      h % 32768 = 14866 ∨
      h % 32768 = 15174 ∨
      h % 32768 = 15196 ∨
      h % 32768 = 15260 ∨
      h % 32768 = 15542 ∨
      h % 32768 = 15634 ∨
      h % 32768 = 15666 ∨
      h % 32768 = 15840 ∨
      h % 32768 = 15868 ∨
      h % 32768 = 15890 ∨
      h % 32768 = 15942 ∨
      h % 32768 = 16248 ∨
      h % 32768 = 16284 ∨
      h % 32768 = 16338 ∨
      h % 32768 = 16454 ∨
      h % 32768 = 16562 ∨
      h % 32768 = 16914 ∨
      h % 32768 = 16966 ∨
      h % 32768 = 17074 ∨
      h % 32768 = 17100 ∨
      h % 32768 = 17222 ∨
      h % 32768 = 17272 ∨
      h % 32768 = 17426 ∨
      h % 32768 = 17494 ∨
      h % 32768 = 17596 ∨
      h % 32768 = 18202 ∨
      h % 32768 = 18386 ∨
      h % 32768 = 18502 ∨
      h % 32768 = 18610 ∨
      h % 32768 = 18886 ∨
      h % 32768 = 18962 ∨
      h % 32768 = 19270 ∨
      h % 32768 = 19320 ∨
      h % 32768 = 19582 ∨
      h % 32768 = 19960 ∨
      h % 32768 = 19986 ∨
      h % 32768 = 20146 ∨
      h % 32768 = 20344 ∨
      h % 32768 = 20380 ∨
      h % 32768 = 20550 ∨
      h % 32768 = 20658 ∨
      h % 32768 = 20930 ∨
      h % 32768 = 21062 ∨
      h % 32768 = 21170 ∨
      h % 32768 = 21340 ∨
      h % 32768 = 21368 ∨
      h % 32768 = 21404 ∨
      h % 32768 = 21426 ∨
      h % 32768 = 22086 ∨
      h % 32768 = 22162 ∨
      h % 32768 = 22194 ∨
      h % 32768 = 22298 ∨
      h % 32768 = 22450 ∨
      h % 32768 = 22460 ∨
      h % 32768 = 22598 ∨
      h % 32768 = 22642 ∨
      h % 32768 = 22706 ∨
      h % 32768 = 22712 ∨
      h % 32768 = 22930 ∨
      h % 32768 = 22978 ∨
      h % 32768 = 23388 ∨
      h % 32768 = 23452 ∨
      h % 32768 = 23678 ∨
      h % 32768 = 24082 ∨
      h % 32768 = 24092 ∨
      h % 32768 = 24134 ∨
      h % 32768 = 24140 ∨
      h % 32768 = 24440 ∨
      h % 32768 = 24476 ∨
      h % 32768 = 24530 ∨
      h % 32768 = 24582 ∨
      h % 32768 = 24646 ∨
      h % 32768 = 24754 ∨
      h % 32768 = 25106 ∨
      h % 32768 = 25158 ∨
      h % 32768 = 25266 ∨
      h % 32768 = 25410 ∨
      h % 32768 = 25414 ∨
      h % 32768 = 25436 ∨
      h % 32768 = 25500 ∨
      h % 32768 = 26178 ∨
      h % 32768 = 26182 ∨
      h % 32768 = 26694 ∨
      h % 32768 = 26802 ∨
      h % 32768 = 27026 ∨
      h % 32768 = 27186 ∨
      h % 32768 = 27512 ∨
      h % 32768 = 27570 ∨
      h % 32768 = 27830 ∨
      h % 32768 = 28128 ∨
      h % 32768 = 28178 ∨
      h % 32768 = 28236 ∨
      h % 32768 = 28338 ∨
      h % 32768 = 28536 ∨
      h % 32768 = 28572 ∨
      h % 32768 = 28742 ∨
      h % 32768 = 28850 ∨
      h % 32768 = 28948 ∨
      h % 32768 = 29254 ∨
      h % 32768 = 29304 ∨
      h % 32768 = 29362 ∨
      h % 32768 = 29446 ∨
      h % 32768 = 29618 ∨
      h % 32768 = 29714 ∨
      h % 32768 = 30274 ∨
      h % 32768 = 30674 ∨
      h % 32768 = 30790 ∨
      h % 32768 = 30898 ∨
      h % 32768 = 31014 ∨
      h % 32768 = 31170 ∨
      h % 32768 = 31174 ∨
      h % 32768 = 31250 ∨
      h % 32768 = 31282 ∨
      h % 32768 = 31324 ∨
      h % 32768 = 31558 ∨
      h % 32768 = 31580 ∨
      h % 32768 = 31644 ∨
      h % 32768 = 31666 ∨
      h % 32768 = 32194 ∨
      h % 32768 = 32274 ∨
      h % 32768 = 32326 ∨
      h % 32768 = 32632 ∨
      h % 32768 = 32668 ∨
      h % 32768 = 32694 ∨
      h % 32768 = 32722) :
    Row314CommonRank.Paid W h :=
  paid_of_merged W h (merged20_of_mod hh)

theorem not_source20_of_mod (L : ℕ) {h : ℕ}
    (hh : h % 32768 = 70 ∨
      h % 32768 = 178 ∨
      h % 32768 = 530 ∨
      h % 32768 = 582 ∨
      h % 32768 = 668 ∨
      h % 32768 = 690 ∨
      h % 32768 = 838 ∨
      h % 32768 = 1042 ∨
      h % 32768 = 1158 ∨
      h % 32768 = 1212 ∨
      h % 32768 = 1714 ∨
      h % 32768 = 2118 ∨
      h % 32768 = 2226 ∨
      h % 32768 = 2930 ∨
      h % 32768 = 2936 ∨
      h % 32768 = 3198 ∨
      h % 32768 = 3270 ∨
      h % 32768 = 3576 ∨
      h % 32768 = 3602 ∨
      h % 32768 = 3762 ∨
      h % 32768 = 3960 ∨
      h % 32768 = 3996 ∨
      h % 32768 = 4122 ∨
      h % 32768 = 4166 ∨
      h % 32768 = 4274 ∨
      h % 32768 = 4406 ∨
      h % 32768 = 4546 ∨
      h % 32768 = 4678 ∨
      h % 32768 = 4786 ∨
      h % 32768 = 4984 ∨
      h % 32768 = 5042 ∨
      h % 32768 = 5308 ∨
      h % 32768 = 5810 ∨
      h % 32768 = 5914 ∨
      h % 32768 = 6214 ∨
      h % 32768 = 6322 ∨
      h % 32768 = 6594 ∨
      h % 32768 = 7004 ∨
      h % 32768 = 7068 ∨
      h % 32768 = 7544 ∨
      h % 32768 = 7672 ∨
      h % 32768 = 7698 ∨
      h % 32768 = 7700 ∨
      h % 32768 = 7708 ∨
      h % 32768 = 7750 ∨
      h % 32768 = 7756 ∨
      h % 32768 = 8056 ∨
      h % 32768 = 8092 ∨
      h % 32768 = 8146 ∨
      h % 32768 = 8198 ∨
      h % 32768 = 8262 ∨
      h % 32768 = 8370 ∨
      h % 32768 = 8468 ∨
      h % 32768 = 8642 ∨
      h % 32768 = 8722 ∨
      h % 32768 = 8774 ∨
      h % 32768 = 8882 ∨
      h % 32768 = 9030 ∨
      h % 32768 = 9052 ∨
      h % 32768 = 9116 ∨
      h % 32768 = 9170 ∨
      h % 32768 = 9766 ∨
      h % 32768 = 9798 ∨
      h % 32768 = 10054 ∨
      h % 32768 = 10310 ∨
      h % 32768 = 10418 ∨
      h % 32768 = 10534 ∨
      h % 32768 = 10642 ∨
      h % 32768 = 10802 ∨
      h % 32768 = 11128 ∨
      h % 32768 = 11186 ∨
      h % 32768 = 11342 ∨
      h % 32768 = 11446 ∨
      h % 32768 = 11676 ∨
      h % 32768 = 11744 ∨
      h % 32768 = 11794 ∨
      h % 32768 = 11804 ∨
      h % 32768 = 11954 ∨
      h % 32768 = 12152 ∨
      h % 32768 = 12188 ∨
      h % 32768 = 12294 ∨
      h % 32768 = 12358 ∨
      h % 32768 = 12418 ∨
      h % 32768 = 12466 ∨
      h % 32768 = 12564 ∨
      h % 32768 = 12620 ∨
      h % 32768 = 12670 ∨
      h % 32768 = 12870 ∨
      h % 32768 = 12872 ∨
      h % 32768 = 12978 ∨
      h % 32768 = 13234 ∨
      h % 32768 = 13890 ∨
      h % 32768 = 14290 ∨
      h % 32768 = 14406 ∨
      h % 32768 = 14514 ∨
      h % 32768 = 14630 ∨
      h % 32768 = 14786 ∨
      h % 32768 = 14790 ∨
      h % 32768 = 14866 ∨
      h % 32768 = 15174 ∨
      h % 32768 = 15196 ∨
      h % 32768 = 15260 ∨
      h % 32768 = 15542 ∨
      h % 32768 = 15634 ∨
      h % 32768 = 15666 ∨
      h % 32768 = 15840 ∨
      h % 32768 = 15868 ∨
      h % 32768 = 15890 ∨
      h % 32768 = 15942 ∨
      h % 32768 = 16248 ∨
      h % 32768 = 16284 ∨
      h % 32768 = 16338 ∨
      h % 32768 = 16454 ∨
      h % 32768 = 16562 ∨
      h % 32768 = 16914 ∨
      h % 32768 = 16966 ∨
      h % 32768 = 17074 ∨
      h % 32768 = 17100 ∨
      h % 32768 = 17222 ∨
      h % 32768 = 17272 ∨
      h % 32768 = 17426 ∨
      h % 32768 = 17494 ∨
      h % 32768 = 17596 ∨
      h % 32768 = 18202 ∨
      h % 32768 = 18386 ∨
      h % 32768 = 18502 ∨
      h % 32768 = 18610 ∨
      h % 32768 = 18886 ∨
      h % 32768 = 18962 ∨
      h % 32768 = 19270 ∨
      h % 32768 = 19320 ∨
      h % 32768 = 19582 ∨
      h % 32768 = 19960 ∨
      h % 32768 = 19986 ∨
      h % 32768 = 20146 ∨
      h % 32768 = 20344 ∨
      h % 32768 = 20380 ∨
      h % 32768 = 20550 ∨
      h % 32768 = 20658 ∨
      h % 32768 = 20930 ∨
      h % 32768 = 21062 ∨
      h % 32768 = 21170 ∨
      h % 32768 = 21340 ∨
      h % 32768 = 21368 ∨
      h % 32768 = 21404 ∨
      h % 32768 = 21426 ∨
      h % 32768 = 22086 ∨
      h % 32768 = 22162 ∨
      h % 32768 = 22194 ∨
      h % 32768 = 22298 ∨
      h % 32768 = 22450 ∨
      h % 32768 = 22460 ∨
      h % 32768 = 22598 ∨
      h % 32768 = 22642 ∨
      h % 32768 = 22706 ∨
      h % 32768 = 22712 ∨
      h % 32768 = 22930 ∨
      h % 32768 = 22978 ∨
      h % 32768 = 23388 ∨
      h % 32768 = 23452 ∨
      h % 32768 = 23678 ∨
      h % 32768 = 24082 ∨
      h % 32768 = 24092 ∨
      h % 32768 = 24134 ∨
      h % 32768 = 24140 ∨
      h % 32768 = 24440 ∨
      h % 32768 = 24476 ∨
      h % 32768 = 24530 ∨
      h % 32768 = 24582 ∨
      h % 32768 = 24646 ∨
      h % 32768 = 24754 ∨
      h % 32768 = 25106 ∨
      h % 32768 = 25158 ∨
      h % 32768 = 25266 ∨
      h % 32768 = 25410 ∨
      h % 32768 = 25414 ∨
      h % 32768 = 25436 ∨
      h % 32768 = 25500 ∨
      h % 32768 = 26178 ∨
      h % 32768 = 26182 ∨
      h % 32768 = 26694 ∨
      h % 32768 = 26802 ∨
      h % 32768 = 27026 ∨
      h % 32768 = 27186 ∨
      h % 32768 = 27512 ∨
      h % 32768 = 27570 ∨
      h % 32768 = 27830 ∨
      h % 32768 = 28128 ∨
      h % 32768 = 28178 ∨
      h % 32768 = 28236 ∨
      h % 32768 = 28338 ∨
      h % 32768 = 28536 ∨
      h % 32768 = 28572 ∨
      h % 32768 = 28742 ∨
      h % 32768 = 28850 ∨
      h % 32768 = 28948 ∨
      h % 32768 = 29254 ∨
      h % 32768 = 29304 ∨
      h % 32768 = 29362 ∨
      h % 32768 = 29446 ∨
      h % 32768 = 29618 ∨
      h % 32768 = 29714 ∨
      h % 32768 = 30274 ∨
      h % 32768 = 30674 ∨
      h % 32768 = 30790 ∨
      h % 32768 = 30898 ∨
      h % 32768 = 31014 ∨
      h % 32768 = 31170 ∨
      h % 32768 = 31174 ∨
      h % 32768 = 31250 ∨
      h % 32768 = 31282 ∨
      h % 32768 = 31324 ∨
      h % 32768 = 31558 ∨
      h % 32768 = 31580 ∨
      h % 32768 = 31644 ∨
      h % 32768 = 31666 ∨
      h % 32768 = 32194 ∨
      h % 32768 = 32274 ∨
      h % 32768 = 32326 ∨
      h % 32768 = 32632 ∨
      h % 32768 = 32668 ∨
      h % 32768 = 32694 ∨
      h % 32768 = 32722) :
    ¬ Row314BinaryOutside.Source L h :=
  not_source_of_merged L h (merged20_of_mod hh)

#print axioms paid20_of_mod
#print axioms not_source20_of_mod

end CollatzConjecture.PaidSourceEmpty20
