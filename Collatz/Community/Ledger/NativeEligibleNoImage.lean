import Collatz.Community.Ledger.ImageLowDonorsEmpty
import Collatz.Community.Ledger.NativeProfileFlow

/-!
# No Image-disjunct (M) helpers in `NativeProfileFlow.Eligible`

`Floor LowDonors c` has three disjuncts. The third, `Image LowDonors c`, is empty by
`ImageLowDonorsEmpty.image_lowDonors_empty`: its source `parent (4775+8192*t)` is
`1375282+2359296*t`, which avoids every LowDonors gate. (The Image helper itself is
`parent (1007+1728*t) = 290098+497664*t`.) So eligibility, and hence `Ready`, only ever
comes from a genuine LowDonors donor or from the 127/226 parent ray.

Also: a form `≡ 82 mod 576` is never `≡ 2098 mod 2304`, so it is never `Eligible`.
-/

namespace CollatzConjecture.NativeEligibleNoImage
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Image parent)

/-- The 127/226 parent-ray branch of `Floor`. -/
def Ray127 (c : ℕ) : Prop := ∃ t : ℕ, c = parent (127+288*t) ∧ Row314FootRank.Foot (parent (226+512*t))

theorem image_parent_1007 (t : ℕ) : parent (1007+1728*t) = 290098+497664*t := by
  show 82+288*(1007+1728*t) = _
  omega

/-- (M) The Image disjunct of `Floor LowDonors` never holds. -/
theorem floor_lowDonors_iff (c : ℕ) : Floor LowDonors c ↔ LowDonors c ∨ Ray127 c := by
  constructor
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (ImageLowDonorsEmpty.image_lowDonors_empty c)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem eligible_source {b c : ℕ} (h : NativeProfileFlow.Eligible b c) : LowDonors c ∨ Ray127 c :=
  (floor_lowDonors_iff c).mp h.1

/-- No `Ready` helper is supplied by the Image disjunct. -/
theorem ready_source {A S a s : ℕ} (h : NativeProfileFlow.Ready A S a s) (z : ℕ) :
    LowDonors (a+s*z) ∨ Ray127 (a+s*z) :=
  eligible_source (h z)

/-- (D/S/C) Forms `≡ 82 mod 576` are never eligible: eligibility forces `c ≡ 2098 mod 2304`. -/
theorem not_eligible_of_mod576 {b c : ℕ} (hc : c % 576 = 82) : ¬NativeProfileFlow.Eligible b c := by
  rintro ⟨-, h, -, -⟩
  omega

theorem not_ready_of_mod576 {A S a s : ℕ} (ha : a % 576 = 82) : ¬NativeProfileFlow.Ready A S a s := by
  intro h
  have := h 0
  simp only [Nat.mul_zero, Nat.add_zero] at this
  exact not_eligible_of_mod576 ha this

end CollatzConjecture.NativeEligibleNoImage
