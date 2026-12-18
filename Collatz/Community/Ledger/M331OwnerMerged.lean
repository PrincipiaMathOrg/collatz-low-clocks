import Collatz.Community.Ledger.MergedRows2416
import Collatz.Community.Ledger.Row314CommonRank

/-! # M331 owner: Merged on 15 classes (depths 14-16)

Owner `P s = 23186861362 + 36691771392*s` (`= parent (80509935 + 127401984*s)`).
On each class `s ≡ r (mod 2^k)`, k = 14, 15, 16, both arms agree after the clock
`k + 24` (38, 39, 40) as affine forms in `q = s / 2^k`: the odd counts satisfy
o1 = o2 + 2, so the slopes match. Hence `Merged (P s)` and
`Row314CommonRank.Paid W (80509935 + 127401984*s)` for every `W`.
Data: note n-b7840f4632 (source tcejvan19 n-72c02959c0 §3). Only these 15
classes are covered; neither row-314 callback is discharged.
-/

namespace CollatzConjecture.M331OwnerMerged

open Function
open OriginalPaidRayResidual (Merged)

/-- The M331 owner. -/
abbrev owner (s : ℕ) : ℕ := 23186861362 + 36691771392 * s

theorem merged_of_mod {k r a b : ℕ}
    (h1 : shortcutStep^[k + 24] (owner r) = a)
    (h2 : shortcutStep^[k + 24] (9 * owner r - 1) = a)
    (hs1 : shortcutSlope (k + 24) (owner r) * 2187 = b)
    (hs2 : shortcutSlope (k + 24) (9 * owner r - 1) * (9 * 2187) = b)
    {s : ℕ} (hs : s % 2 ^ k = r) : Merged (owner s) := by
  have he : 36691771392 * 2 ^ k = 2 ^ (k + 24) * 2187 := by rw [pow_add]; ring
  obtain ⟨x, y⟩ := MergedRows2416.row_identity (by positivity) he h1 h2 hs1 hs2 (s / 2 ^ k)
  have hrw : owner s = owner r + 36691771392 * 2 ^ k * (s / 2 ^ k) := by
    rw [← hs]; conv_lhs => rw [← Nat.mod_add_div s (2 ^ k)]
    ring
  exact ⟨k + 24, by rw [hrw, x, y]⟩

theorem merged_14692 {s : ℕ} (hs : s % 2 ^ 14 = 14692) : Merged (owner s) :=
  merged_of_mod (a := 759820537253) (b := 847288609443)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_3684 {s : ℕ} (hs : s % 2 ^ 15 = 3684) : Merged (owner s) :=
  merged_of_mod (a := 285822754175) (b := 2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_13624 {s : ℕ} (hs : s % 2 ^ 15 = 13624) : Merged (owner s) :=
  merged_of_mod (a := 1056884348828) (b := 2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_26980 {s : ℕ} (hs : s % 2 ^ 15 = 26980) : Merged (owner s) :=
  merged_of_mod (a := 2092930491503) (b := 2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_356 {s : ℕ} (hs : s % 2 ^ 16 = 356) : Merged (owner s) :=
  merged_of_mod (a := 13832252993) (b := 2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_11876 {s : ℕ} (hs : s % 2 ^ 16 = 11876) : Merged (owner s) :=
  merged_of_mod (a := 1381933816886) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_14340 {s : ℕ} (hs : s % 2 ^ 16 = 14340) : Merged (owner s) :=
  merged_of_mod (a := 556212803276) (b := 2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_17252 {s : ℕ} (hs : s % 2 ^ 16 = 17252) : Merged (owner s) :=
  merged_of_mod (a := 669157036859) (b := 2541865828329)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_20132 {s : ℕ} (hs : s % 2 ^ 16 = 20132) : Merged (owner s) :=
  merged_of_mod (a := 2342580375053) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_28644 {s : ℕ} (hs : s % 2 ^ 16 = 28644) : Merged (owner s) :=
  merged_of_mod (a := 3333014423396) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_31438 {s : ℕ} (hs : s % 2 ^ 16 = 31438) : Merged (owner s) :=
  merged_of_mod (a := 3658116952892) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_35172 {s : ℕ} (hs : s % 2 ^ 16 = 35172) : Merged (owner s) :=
  merged_of_mod (a := 4092595422878) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_48548 {s : ℕ} (hs : s % 2 ^ 16 = 48548) : Merged (owner s) :=
  merged_of_mod (a := 5648991784559) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_54584 {s : ℕ} (hs : s % 2 ^ 16 = 54584) : Merged (owner s) :=
  merged_of_mod (a := 6351324951359) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

theorem merged_57166 {s : ℕ} (hs : s % 2 ^ 16 = 57166) : Merged (owner s) :=
  merged_of_mod (a := 6651759715553) (b := 7625597484987)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

/-- The 15 classes of n-b7840f4632. -/
def Class (s : ℕ) : Prop :=
  s % 2 ^ 14 = 14692 ∨
  s % 2 ^ 15 = 3684 ∨
  s % 2 ^ 15 = 13624 ∨
  s % 2 ^ 15 = 26980 ∨
  s % 2 ^ 16 = 356 ∨
  s % 2 ^ 16 = 11876 ∨
  s % 2 ^ 16 = 14340 ∨
  s % 2 ^ 16 = 17252 ∨
  s % 2 ^ 16 = 20132 ∨
  s % 2 ^ 16 = 28644 ∨
  s % 2 ^ 16 = 31438 ∨
  s % 2 ^ 16 = 35172 ∨
  s % 2 ^ 16 = 48548 ∨
  s % 2 ^ 16 = 54584 ∨
  s % 2 ^ 16 = 57166

theorem merged {s : ℕ} (hs : Class s) : Merged (owner s) := by
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact merged_14692 h
  · exact merged_3684 h
  · exact merged_13624 h
  · exact merged_26980 h
  · exact merged_356 h
  · exact merged_11876 h
  · exact merged_14340 h
  · exact merged_17252 h
  · exact merged_20132 h
  · exact merged_28644 h
  · exact merged_31438 h
  · exact merged_35172 h
  · exact merged_48548 h
  · exact merged_54584 h
  · exact merged_57166 h

/-- Paid for any wallet on the 15 classes. -/
theorem paid (W : ℕ → ℕ) {s : ℕ} (hs : Class s) :
    Row314CommonRank.Paid W (80509935 + 127401984 * s) := by
  left
  have e : Row314CommonRank.parent (80509935 + 127401984 * s) = owner s := by
    simp only [Row314CommonRank.parent, owner]; ring
  rw [e]
  exact merged hs

end CollatzConjecture.M331OwnerMerged
