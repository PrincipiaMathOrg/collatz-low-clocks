import Collatz.Community.Ledger.RegistryAllBandAssembly
import Collatz.Community.Ledger.RegistryCanonicalHistogram
import Collatz.Community.Ledger.RegistryCensusBelowTwenty
import Collatz.Community.Ledger.RegistryPriceCertificate

/-! Uniform comparison of the literal binary-length survivor set of the
canonical paper table with its original physical row zero. -/
namespace CollatzConjecture.RegistryOriginalComparison
open RegistryParentCover RegistryRowZeroWordCount TriplingMersenneSupport

open Classical in
private theorem source_eq (L : ℕ) :
    (Finset.Ico (2^L) (2^(L+1))).filter S=actual L := by
  ext x
  simp only [actual,bandOf,Finset.mem_filter]

open Classical in
private theorem zero_eq (L : ℕ) :
    (Finset.Ico (2^L) (2^(L+1))).filter (fun B =>
        154 ≤ B ∧ B%144=10 ∧ FullHorizonOccupancy.Live (4*B-1))=rowZeroBand L := by
  ext x
  simp only [rowZeroBand,RowZero,Finset.mem_filter]

theorem small {L : ℕ} (lo : L<20) : (actual L).card ≤ 2*(rowZeroBand L).card := by
  classical
  rw [←source_eq,←zero_eq]
  apply RegistryCensusBelowTwenty.census_below_twenty <;> assumption

theorem unconditional (L : ℕ) :
    1000000*(actual L).card ≤ 131247233*(rowZeroBand L).card :=
  RegistryAllBandAssembly.all_micro (fun _ h => small h)
    RegistryCanonicalHistogram.candidates20 RegistryCanonicalHistogram.candidates21
    RegistryCanonicalHistogram.registry_perm (fun _ mem => RegistryCanonicalHistogram.row_valid mem)
    (fun _ mem => RegistryPriceCertificate.approved mem)

open Classical in
theorem literal_all_sizes (L : ℕ) :
    1000000*((Finset.Ico (2^L) (2^(L+1))).filter TriplingMersenneSupport.S).card ≤
      131247233*((Finset.Ico (2^L) (2^(L+1))).filter (fun B =>
        154 ≤ B ∧ B%144=10 ∧ FullHorizonOccupancy.Live (4*B-1))).card := by
  rw [source_eq,zero_eq]
  exact unconditional L

private theorem round_up {A z : ℕ} (h : 1000000*A ≤ 131247233*z) : A ≤ 132*z := by omega

theorem integer_comparison (L : ℕ) : (actual L).card ≤ 132*(rowZeroBand L).card :=
  round_up (unconditional L)

theorem requested_all_sizes (L : ℕ) : (actual L).card ≤ 980*(rowZeroBand L).card :=
  (integer_comparison L).trans (Nat.mul_le_mul_right _ (by decide : 132 ≤ 980))

theorem requested_finite {L : ℕ} (_lo : 20 ≤ L) (_hi : L ≤ 3000) :
    (actual L).card ≤ 285*(rowZeroBand L).card :=
  (integer_comparison L).trans (Nat.mul_le_mul_right _ (by decide : 132 ≤ 285))

end CollatzConjecture.RegistryOriginalComparison
