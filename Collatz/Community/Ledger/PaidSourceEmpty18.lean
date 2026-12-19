import Mathlib
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.QBDirectMeeting18

/-!
# Paid / Source-empty bridge at t = 18: twenty-eight h-classes mod 8192

Extension of PaidSourceEmpty (t = 16/17 classes) using
QBDirectMeeting18: for h in the twenty-eight classes
2 * u mod 8192 with u a t = 18 meeting class mod 4096, parent
82 + 288h = 82 + 576 * (h / 2) is Merged (t = 18 for the ten new
classes, t = 17 for the eighteen lifts), hence h is Paid for
every W and not Source for any L. Direct-meeting classes never
enter Source/Remaining', correcting Source-coverage accounting
toward open_steps_iff_outside. General Q(B) and S cover open.
-/

namespace CollatzConjecture.PaidSourceEmpty18

open CollatzConjecture.PaidSourceEmpty

theorem merged18_of_mod {h : ℕ}
    (hh : h % 8192 = 70 ∨
      h % 8192 = 178 ∨
      h % 8192 = 530 ∨
      h % 8192 = 582 ∨
      h % 8192 = 690 ∨
      h % 8192 = 838 ∨
      h % 8192 = 2118 ∨
      h % 8192 = 2226 ∨
      h % 8192 = 2936 ∨
      h % 8192 = 3602 ∨
      h % 8192 = 3762 ∨
      h % 8192 = 3960 ∨
      h % 8192 = 3996 ∨
      h % 8192 = 4166 ∨
      h % 8192 = 4274 ∨
      h % 8192 = 4678 ∨
      h % 8192 = 4786 ∨
      h % 8192 = 5042 ∨
      h % 8192 = 6214 ∨
      h % 8192 = 6322 ∨
      h % 8192 = 6594 ∨
      h % 8192 = 7004 ∨
      h % 8192 = 7068 ∨
      h % 8192 = 7698 ∨
      h % 8192 = 7750 ∨
      h % 8192 = 8056 ∨
      h % 8192 = 8092 ∨
      h % 8192 = 8146) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  have hu : h / 2 % 4096 = 35 ∨
      h / 2 % 4096 = 89 ∨
      h / 2 % 4096 = 265 ∨
      h / 2 % 4096 = 291 ∨
      h / 2 % 4096 = 345 ∨
      h / 2 % 4096 = 419 ∨
      h / 2 % 4096 = 1059 ∨
      h / 2 % 4096 = 1113 ∨
      h / 2 % 4096 = 1468 ∨
      h / 2 % 4096 = 1801 ∨
      h / 2 % 4096 = 1881 ∨
      h / 2 % 4096 = 1980 ∨
      h / 2 % 4096 = 1998 ∨
      h / 2 % 4096 = 2083 ∨
      h / 2 % 4096 = 2137 ∨
      h / 2 % 4096 = 2339 ∨
      h / 2 % 4096 = 2393 ∨
      h / 2 % 4096 = 2521 ∨
      h / 2 % 4096 = 3107 ∨
      h / 2 % 4096 = 3161 ∨
      h / 2 % 4096 = 3297 ∨
      h / 2 % 4096 = 3502 ∨
      h / 2 % 4096 = 3534 ∨
      h / 2 % 4096 = 3849 ∨
      h / 2 % 4096 = 3875 ∨
      h / 2 % 4096 = 4028 ∨
      h / 2 % 4096 = 4046 ∨
      h / 2 % 4096 = 4073 := by
    omega
  rcases hu with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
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

theorem paid18_of_mod (W : ℕ → ℕ) {h : ℕ}
    (hh : h % 8192 = 70 ∨
      h % 8192 = 178 ∨
      h % 8192 = 530 ∨
      h % 8192 = 582 ∨
      h % 8192 = 690 ∨
      h % 8192 = 838 ∨
      h % 8192 = 2118 ∨
      h % 8192 = 2226 ∨
      h % 8192 = 2936 ∨
      h % 8192 = 3602 ∨
      h % 8192 = 3762 ∨
      h % 8192 = 3960 ∨
      h % 8192 = 3996 ∨
      h % 8192 = 4166 ∨
      h % 8192 = 4274 ∨
      h % 8192 = 4678 ∨
      h % 8192 = 4786 ∨
      h % 8192 = 5042 ∨
      h % 8192 = 6214 ∨
      h % 8192 = 6322 ∨
      h % 8192 = 6594 ∨
      h % 8192 = 7004 ∨
      h % 8192 = 7068 ∨
      h % 8192 = 7698 ∨
      h % 8192 = 7750 ∨
      h % 8192 = 8056 ∨
      h % 8192 = 8092 ∨
      h % 8192 = 8146) :
    Row314CommonRank.Paid W h :=
  paid_of_merged W h (merged18_of_mod hh)

theorem not_source18_of_mod (L : ℕ) {h : ℕ}
    (hh : h % 8192 = 70 ∨
      h % 8192 = 178 ∨
      h % 8192 = 530 ∨
      h % 8192 = 582 ∨
      h % 8192 = 690 ∨
      h % 8192 = 838 ∨
      h % 8192 = 2118 ∨
      h % 8192 = 2226 ∨
      h % 8192 = 2936 ∨
      h % 8192 = 3602 ∨
      h % 8192 = 3762 ∨
      h % 8192 = 3960 ∨
      h % 8192 = 3996 ∨
      h % 8192 = 4166 ∨
      h % 8192 = 4274 ∨
      h % 8192 = 4678 ∨
      h % 8192 = 4786 ∨
      h % 8192 = 5042 ∨
      h % 8192 = 6214 ∨
      h % 8192 = 6322 ∨
      h % 8192 = 6594 ∨
      h % 8192 = 7004 ∨
      h % 8192 = 7068 ∨
      h % 8192 = 7698 ∨
      h % 8192 = 7750 ∨
      h % 8192 = 8056 ∨
      h % 8192 = 8092 ∨
      h % 8192 = 8146) :
    ¬ Row314BinaryOutside.Source L h :=
  not_source_of_merged L h (merged18_of_mod hh)

#print axioms paid18_of_mod
#print axioms not_source18_of_mod

end CollatzConjecture.PaidSourceEmpty18
