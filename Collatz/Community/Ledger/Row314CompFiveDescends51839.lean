import Collatz.Community.Ledger.Row314SmallerTransfers

/-! Row 314 companion five: the last coarse leaf h ≡ 51839 mod 65536 of note n-d1a272ab86 §1,
left out of `Row314CompFiveDescends`. The caller `82+288*(51839+65536*s)` meets the smaller live
row-314 helper `590482+746496*s = 82+288*(2050+2592*s)` on both arms (clocks 11/0 and 19/8).
Caveat (recorded, not used here): the helper lies in the H1 cut class 65170 mod 147456
exactly when s ≡ 7 mod 16 (`helper_cut_iff`). -/

namespace CollatzConjecture.Row314CompFiveDescends51839

open Row314SmallerTransfers
open private donorLive fromJoins from Collatz.Community.Ledger.Row314SmallerTransfers

theorem source_51839 (s : ℕ) : Descends (82+288*(51839+65536*s)) := by
  let a : TriplingLowerAffineForm := ⟨14929714,18874368⟩
  let c : TriplingLowerAffineForm := ⟨590482,746496⟩
  have live := donorLive (2050+2592*s) (by omega) (by omega) (by omega)
  rw [show 82+288*(2050+2592*s)=c.value s by dsimp [c,TriplingLowerAffineForm.value]; omega] at live
  rw [show 82+288*(51839+65536*s)=a.value s by dsimp [a,TriplingLowerAffineForm.value]; omega]
  apply fromJoins (i:=11) (j:=0) (k:=19) (l:=8) (c:=c)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) s _ _ live
  · dsimp [a,c,TriplingLowerAffineForm.value]; omega
  · dsimp [c,TriplingLowerAffineForm.value]; omega

/-- The helper is in the H1 cut class exactly on s ≡ 7 mod 16. -/
theorem helper_cut_iff (s : ℕ) : (590482+746496*s) % 147456 = 65170 ↔ s % 16 = 7 := by
  omega

#print axioms source_51839
#print axioms helper_cut_iff
end CollatzConjecture.Row314CompFiveDescends51839
