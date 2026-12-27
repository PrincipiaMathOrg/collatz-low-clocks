import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting
import Collatz.Community.Ledger.QBDirectMeeting17
import Collatz.Community.Ledger.Row314BinaryClosure
import Collatz.Community.Ledger.Row314CommonRank

/-!
# Paid / Source-empty bridge for the direct-meeting classes

Correction n-8ed3d021bc: the t = 16 direct-meeting classes
h = 70, 178 mod 2048 are Paid for every weight W (via Merged of
parent h = 82 + 288h, meeting at t = 16 by
QBDirectMeeting.meet_of_mod at u = h / 2), hence are not
Row314BinaryOutside.Source for any L (Source requires not Paid).
General form: Merged (82 + 288h) alone gives Paid W h and
not Source L h. This makes Lean-established that direct-meeting
classes never enter Source/Remaining', correcting Source-coverage
accounting toward open_steps_iff_outside. Batched t = 17 extension: h in {70,178,582,690,2118,2226,3602,3960,3996} mod 4096 likewise Paid/not Source via QBDirectMeeting17.meet17_* at u = h/2. General Q(B), off-chart
Outside and S cover remain open.
-/

namespace CollatzConjecture.PaidSourceEmpty

theorem paid_of_merged (W : ℕ → ℕ) (h : ℕ)
    (hm : OriginalPaidRayResidual.Merged (82 + 288 * h)) :
    Row314CommonRank.Paid W h := by
  show OriginalPaidRayResidual.Merged (82 + 288 * h) ∨ _
  exact Or.inl hm

theorem not_source_of_merged (L h : ℕ)
    (hm : OriginalPaidRayResidual.Merged (82 + 288 * h)) :
    ¬ Row314BinaryOutside.Source L h := by
  rintro ⟨-, hnp, -, -⟩
  exact hnp (paid_of_merged _ h hm)

theorem merged_of_mod {h : ℕ} (hh : h % 2048 = 70 ∨ h % 2048 = 178) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  refine ⟨16, ?_⟩
  rw [hpar]
  exact QBDirectMeeting.meet_of_mod (by omega)

theorem paid_of_mod (W : ℕ → ℕ) {h : ℕ}
    (hh : h % 2048 = 70 ∨ h % 2048 = 178) :
    Row314CommonRank.Paid W h :=
  paid_of_merged W h (merged_of_mod hh)

theorem not_source_of_mod (L : ℕ) {h : ℕ}
    (hh : h % 2048 = 70 ∨ h % 2048 = 178) :
    ¬ Row314BinaryOutside.Source L h :=
  not_source_of_merged L h (merged_of_mod hh)

#print axioms paid_of_merged
#print axioms not_source_of_merged
#print axioms paid_of_mod
#print axioms not_source_of_mod

theorem merged17_of_mod {h : ℕ}
    (hh : h % 4096 = 70 ∨ h % 4096 = 178 ∨ h % 4096 = 582 ∨
      h % 4096 = 690 ∨ h % 4096 = 2118 ∨ h % 4096 = 2226 ∨
      h % 4096 = 3602 ∨ h % 4096 = 3960 ∨ h % 4096 = 3996) :
    OriginalPaidRayResidual.Merged (82 + 288 * h) := by
  have hpar : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  refine ⟨17, ?_⟩
  rw [hpar]
  have hu : h / 2 % 2048 = 35 ∨ h / 2 % 2048 = 89 ∨ h / 2 % 2048 = 291 ∨
      h / 2 % 2048 = 345 ∨ h / 2 % 2048 = 1059 ∨ h / 2 % 2048 = 1113 ∨
      h / 2 % 2048 = 1801 ∨ h / 2 % 2048 = 1980 ∨ h / 2 % 2048 = 1998 := by
    omega
  rcases hu with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · have hu' : h / 2 = 35 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_35 _).1.trans
      (QBDirectMeeting17.meet17_35 _).2.symm
  · have hu' : h / 2 = 89 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_89 _).1.trans
      (QBDirectMeeting17.meet17_89 _).2.symm
  · have hu' : h / 2 = 291 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_291 _).1.trans
      (QBDirectMeeting17.meet17_291 _).2.symm
  · have hu' : h / 2 = 345 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_345 _).1.trans
      (QBDirectMeeting17.meet17_345 _).2.symm
  · have hu' : h / 2 = 1059 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_1059 _).1.trans
      (QBDirectMeeting17.meet17_1059 _).2.symm
  · have hu' : h / 2 = 1113 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_1113 _).1.trans
      (QBDirectMeeting17.meet17_1113 _).2.symm
  · have hu' : h / 2 = 1801 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_1801 _).1.trans
      (QBDirectMeeting17.meet17_1801 _).2.symm
  · have hu' : h / 2 = 1980 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_1980 _).1.trans
      (QBDirectMeeting17.meet17_1980 _).2.symm
  · have hu' : h / 2 = 1998 + 2048 * (h / 2 / 2048) := by omega
    rw [hu']
    exact (QBDirectMeeting17.meet17_1998 _).1.trans
      (QBDirectMeeting17.meet17_1998 _).2.symm

theorem paid17_of_mod (W : ℕ → ℕ) {h : ℕ}
    (hh : h % 4096 = 70 ∨ h % 4096 = 178 ∨ h % 4096 = 582 ∨
      h % 4096 = 690 ∨ h % 4096 = 2118 ∨ h % 4096 = 2226 ∨
      h % 4096 = 3602 ∨ h % 4096 = 3960 ∨ h % 4096 = 3996) :
    Row314CommonRank.Paid W h :=
  paid_of_merged W h (merged17_of_mod hh)

theorem not_source17_of_mod (L : ℕ) {h : ℕ}
    (hh : h % 4096 = 70 ∨ h % 4096 = 178 ∨ h % 4096 = 582 ∨
      h % 4096 = 690 ∨ h % 4096 = 2118 ∨ h % 4096 = 2226 ∨
      h % 4096 = 3602 ∨ h % 4096 = 3960 ∨ h % 4096 = 3996) :
    ¬ Row314BinaryOutside.Source L h :=
  not_source_of_merged L h (merged17_of_mod hh)

#print axioms paid17_of_mod
#print axioms not_source17_of_mod

end CollatzConjecture.PaidSourceEmpty
