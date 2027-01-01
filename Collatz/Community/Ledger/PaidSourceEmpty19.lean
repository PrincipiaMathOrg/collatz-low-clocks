import Mathlib
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.QBDirectMeeting19

/-!
# Paid / Source-empty bridge at t = 19: eighty-two h-classes mod 16384

lean-e, 2026-12-16.  Extension of PaidSourceEmpty18 using
QBDirectMeeting19A/B: for h in the eighty-two classes 2 * u mod 16384
with u a t = 19 meeting class mod 8192, parent 82 + 288h =
82 + 576 * (h / 2) is Merged (t = 19 new, t = 18/17 lifts), hence h
is Paid for every W and not Source for any L.  Direct-meeting classes
never enter Source/Remaining', correcting Source-coverage accounting
toward open_steps_iff_outside.  General Q(B) and S cover open.
-/

namespace CollatzConjecture.PaidSourceEmpty19

open CollatzConjecture.PaidSourceEmpty

theorem merged19_of_mod {h : ℕ}
    (hh : h % 16384 = 70 ∨
      h % 16384 = 178 ∨
      h % 16384 = 530 ∨
      h % 16384 = 582 ∨
      h % 16384 = 690 ∨
      h % 16384 = 838 ∨
      h % 16384 = 1042 ∨
      h % 16384 = 1212 ∨
      h % 16384 = 2118 ∨
      h % 16384 = 2226 ∨
      h % 16384 = 2936 ∨
      h % 16384 = 3198 ∨
      h % 16384 = 3576 ∨
      h % 16384 = 3602 ∨
      h % 16384 = 3762 ∨
      h % 16384 = 3960 ∨
      h % 16384 = 3996 ∨
      h % 16384 = 4166 ∨
      h % 16384 = 4274 ∨
      h % 16384 = 4546 ∨
      h % 16384 = 4678 ∨
      h % 16384 = 4786 ∨
      h % 16384 = 4984 ∨
      h % 16384 = 5042 ∨
      h % 16384 = 5810 ∨
      h % 16384 = 5914 ∨
      h % 16384 = 6214 ∨
      h % 16384 = 6322 ∨
      h % 16384 = 6594 ∨
      h % 16384 = 7004 ∨
      h % 16384 = 7068 ∨
      h % 16384 = 7698 ∨
      h % 16384 = 7708 ∨
      h % 16384 = 7750 ∨
      h % 16384 = 7756 ∨
      h % 16384 = 8056 ∨
      h % 16384 = 8092 ∨
      h % 16384 = 8146 ∨
      h % 16384 = 8198 ∨
      h % 16384 = 8262 ∨
      h % 16384 = 8370 ∨
      h % 16384 = 8722 ∨
      h % 16384 = 8774 ∨
      h % 16384 = 8882 ∨
      h % 16384 = 9030 ∨
      h % 16384 = 9052 ∨
      h % 16384 = 9116 ∨
      h % 16384 = 9798 ∨
      h % 16384 = 10310 ∨
      h % 16384 = 10418 ∨
      h % 16384 = 10642 ∨
      h % 16384 = 10802 ∨
      h % 16384 = 11128 ∨
      h % 16384 = 11186 ∨
      h % 16384 = 11446 ∨
      h % 16384 = 11744 ∨
      h % 16384 = 11794 ∨
      h % 16384 = 11954 ∨
      h % 16384 = 12152 ∨
      h % 16384 = 12188 ∨
      h % 16384 = 12358 ∨
      h % 16384 = 12466 ∨
      h % 16384 = 12564 ∨
      h % 16384 = 12870 ∨
      h % 16384 = 12978 ∨
      h % 16384 = 13234 ∨
      h % 16384 = 13890 ∨
      h % 16384 = 14290 ∨
      h % 16384 = 14406 ∨
      h % 16384 = 14514 ∨
      h % 16384 = 14630 ∨
      h % 16384 = 14786 ∨
      h % 16384 = 14790 ∨
      h % 16384 = 14866 ∨
      h % 16384 = 15174 ∨
      h % 16384 = 15196 ∨
      h % 16384 = 15260 ∨
      h % 16384 = 15890 ∨
      h % 16384 = 15942 ∨
      h % 16384 = 16248 ∨
      h % 16384 = 16284 ∨
      h % 16384 = 16338) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rcases hh with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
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
  · have hu' : h / 2 = 606 + 8192 * (h / 2 / 8192) := by omega
    refine ⟨19, ?_⟩
    rw [hpar, hu']
    exact (QBDirectMeeting19A.meet19_606 _).1.trans
      (QBDirectMeeting19A.meet19_606 _).2.symm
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

theorem paid19_of_mod (W : ℕ) {h : ℕ}
    (hh : h % 16384 = 70 ∨
      h % 16384 = 178 ∨
      h % 16384 = 530 ∨
      h % 16384 = 582 ∨
      h % 16384 = 690 ∨
      h % 16384 = 838 ∨
      h % 16384 = 1042 ∨
      h % 16384 = 1212 ∨
      h % 16384 = 2118 ∨
      h % 16384 = 2226 ∨
      h % 16384 = 2936 ∨
      h % 16384 = 3198 ∨
      h % 16384 = 3576 ∨
      h % 16384 = 3602 ∨
      h % 16384 = 3762 ∨
      h % 16384 = 3960 ∨
      h % 16384 = 3996 ∨
      h % 16384 = 4166 ∨
      h % 16384 = 4274 ∨
      h % 16384 = 4546 ∨
      h % 16384 = 4678 ∨
      h % 16384 = 4786 ∨
      h % 16384 = 4984 ∨
      h % 16384 = 5042 ∨
      h % 16384 = 5810 ∨
      h % 16384 = 5914 ∨
      h % 16384 = 6214 ∨
      h % 16384 = 6322 ∨
      h % 16384 = 6594 ∨
      h % 16384 = 7004 ∨
      h % 16384 = 7068 ∨
      h % 16384 = 7698 ∨
      h % 16384 = 7708 ∨
      h % 16384 = 7750 ∨
      h % 16384 = 7756 ∨
      h % 16384 = 8056 ∨
      h % 16384 = 8092 ∨
      h % 16384 = 8146 ∨
      h % 16384 = 8198 ∨
      h % 16384 = 8262 ∨
      h % 16384 = 8370 ∨
      h % 16384 = 8722 ∨
      h % 16384 = 8774 ∨
      h % 16384 = 8882 ∨
      h % 16384 = 9030 ∨
      h % 16384 = 9052 ∨
      h % 16384 = 9116 ∨
      h % 16384 = 9798 ∨
      h % 16384 = 10310 ∨
      h % 16384 = 10418 ∨
      h % 16384 = 10642 ∨
      h % 16384 = 10802 ∨
      h % 16384 = 11128 ∨
      h % 16384 = 11186 ∨
      h % 16384 = 11446 ∨
      h % 16384 = 11744 ∨
      h % 16384 = 11794 ∨
      h % 16384 = 11954 ∨
      h % 16384 = 12152 ∨
      h % 16384 = 12188 ∨
      h % 16384 = 12358 ∨
      h % 16384 = 12466 ∨
      h % 16384 = 12564 ∨
      h % 16384 = 12870 ∨
      h % 16384 = 12978 ∨
      h % 16384 = 13234 ∨
      h % 16384 = 13890 ∨
      h % 16384 = 14290 ∨
      h % 16384 = 14406 ∨
      h % 16384 = 14514 ∨
      h % 16384 = 14630 ∨
      h % 16384 = 14786 ∨
      h % 16384 = 14790 ∨
      h % 16384 = 14866 ∨
      h % 16384 = 15174 ∨
      h % 16384 = 15196 ∨
      h % 16384 = 15260 ∨
      h % 16384 = 15890 ∨
      h % 16384 = 15942 ∨
      h % 16384 = 16248 ∨
      h % 16384 = 16284 ∨
      h % 16384 = 16338) :
    Row314CommonRank.Paid W h :=
  paid_of_merged W h (merged19_of_mod hh)

theorem not_source19_of_mod (L : ℕ) {h : ℕ}
    (hh : h % 16384 = 70 ∨
      h % 16384 = 178 ∨
      h % 16384 = 530 ∨
      h % 16384 = 582 ∨
      h % 16384 = 690 ∨
      h % 16384 = 838 ∨
      h % 16384 = 1042 ∨
      h % 16384 = 1212 ∨
      h % 16384 = 2118 ∨
      h % 16384 = 2226 ∨
      h % 16384 = 2936 ∨
      h % 16384 = 3198 ∨
      h % 16384 = 3576 ∨
      h % 16384 = 3602 ∨
      h % 16384 = 3762 ∨
      h % 16384 = 3960 ∨
      h % 16384 = 3996 ∨
      h % 16384 = 4166 ∨
      h % 16384 = 4274 ∨
      h % 16384 = 4546 ∨
      h % 16384 = 4678 ∨
      h % 16384 = 4786 ∨
      h % 16384 = 4984 ∨
      h % 16384 = 5042 ∨
      h % 16384 = 5810 ∨
      h % 16384 = 5914 ∨
      h % 16384 = 6214 ∨
      h % 16384 = 6322 ∨
      h % 16384 = 6594 ∨
      h % 16384 = 7004 ∨
      h % 16384 = 7068 ∨
      h % 16384 = 7698 ∨
      h % 16384 = 7708 ∨
      h % 16384 = 7750 ∨
      h % 16384 = 7756 ∨
      h % 16384 = 8056 ∨
      h % 16384 = 8092 ∨
      h % 16384 = 8146 ∨
      h % 16384 = 8198 ∨
      h % 16384 = 8262 ∨
      h % 16384 = 8370 ∨
      h % 16384 = 8722 ∨
      h % 16384 = 8774 ∨
      h % 16384 = 8882 ∨
      h % 16384 = 9030 ∨
      h % 16384 = 9052 ∨
      h % 16384 = 9116 ∨
      h % 16384 = 9798 ∨
      h % 16384 = 10310 ∨
      h % 16384 = 10418 ∨
      h % 16384 = 10642 ∨
      h % 16384 = 10802 ∨
      h % 16384 = 11128 ∨
      h % 16384 = 11186 ∨
      h % 16384 = 11446 ∨
      h % 16384 = 11744 ∨
      h % 16384 = 11794 ∨
      h % 16384 = 11954 ∨
      h % 16384 = 12152 ∨
      h % 16384 = 12188 ∨
      h % 16384 = 12358 ∨
      h % 16384 = 12466 ∨
      h % 16384 = 12564 ∨
      h % 16384 = 12870 ∨
      h % 16384 = 12978 ∨
      h % 16384 = 13234 ∨
      h % 16384 = 13890 ∨
      h % 16384 = 14290 ∨
      h % 16384 = 14406 ∨
      h % 16384 = 14514 ∨
      h % 16384 = 14630 ∨
      h % 16384 = 14786 ∨
      h % 16384 = 14790 ∨
      h % 16384 = 14866 ∨
      h % 16384 = 15174 ∨
      h % 16384 = 15196 ∨
      h % 16384 = 15260 ∨
      h % 16384 = 15890 ∨
      h % 16384 = 15942 ∨
      h % 16384 = 16248 ∨
      h % 16384 = 16284 ∨
      h % 16384 = 16338) :
    ¬ Row314BinaryOutside.Source L h :=
  not_source_of_merged L h (merged19_of_mod hh)

#print axioms paid19_of_mod
#print axioms not_source19_of_mod

end CollatzConjecture.PaidSourceEmpty19
