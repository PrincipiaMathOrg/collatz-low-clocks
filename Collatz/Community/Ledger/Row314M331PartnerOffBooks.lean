import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

/-! The partner of the M331 owner line is on no donor book (note n-a3b15ebc06).

Owner line: `P(s) = 23186861362 + 36691771392*s` (slope `2^24 * 3^7`), see `M331OwnerCore`.
Partner line: `c(s) = 13740362290 + 21743271936*s` (slope `2^28 * 3^4`), with
`27*c(s) = 16*P(s) + 38` (`partner_eq`). In the search of the note it is the only smaller
number of the owner's type `2098 mod 2304` whose lower arm joins the owner's for every `s`.

This file checks the three catalogues that could make `c(s)` cheap, by the method of
`Row314M331OwnerLow`: a gate `const + slope*t` can contain a point of the line only if
`13740362290 = const` modulo `gcd 21743271936 slope`, and no listed gate passes.

* `not_foot`: `c(s)` is in no gate of the 787 companion books (`Row314FootRank.Foot`).
* `not_low`: `c(s)` is in no gate of `Row314JointCheap.Known` and no receipt of
  `Row314JointInterior.PathData`, hence not in `Row314LocalizedFootprints.LowDonors`.

Both hold for every natural `s`. Nothing here says anything about reaching 1. -/
namespace CollatzConjecture.Row314M331PartnerOffBooks
open ThreeHeightSixGateCertificates (Form Gate)
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- The partner line `c(s) = (16*P(s) + 38)/27` of the M331 owner line `P(s)`. -/
def partner (s : ℕ) : ℕ := 13740362290+21743271936*s

theorem partner_eq (s : ℕ) :
    27 * partner s = 16 * (23186861362+36691771392*s) + 38 := by
  unfold partner; omega

private def separates (f : Form) : Bool :=
  let m := Nat.gcd 21743271936 f.slope
  decide (13740362290 % m ≠ f.constant % m)

private theorem separate {f : Form} (pass : separates f = true) (u : ℕ) :
    (13740362290 + 21743271936*u) % f.slope ≠ f.constant % f.slope := by
  intro same
  let m := Nat.gcd 21743271936 f.slope
  have d : m ∣ f.slope := Nat.gcd_dvd_right _ _
  have e : 21743271936 % m = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have both := congrArg (fun z => z % m) same
  change ((13740362290 + 21743271936*u) % f.slope) % m = (f.constant % f.slope) % m at both
  rw [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d] at both
  apply (of_decide_eq_true pass)
  simpa [Nat.add_mod, Nat.mul_mod, e] using both

private theorem foot_rows {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all (fun g => separates g.form) = true := by
  cases book <;> decide +kernel

private theorem cheap_rows {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all (fun g => separates g.form) = true := by
  cases book <;> decide +kernel

private theorem interior_rows {rs : List Row314FootInterior.Receipt}
    (book : Row314JointInterior.PathData rs) :
    rs.all (fun r => separates r.gate.form) = true := by
  cases book <;> decide +kernel

/-- No point of the partner line lies in a gate of a companion book. -/
theorem not_foot (s : ℕ) : ¬ Row314FootRank.Foot (partner s) := by
  unfold partner
  rintro ⟨gs, book, g, hg, eqn⟩
  exact separate (List.all_eq_true.mp (foot_rows book) g hg) s eqn

/-- No point of the partner line is a floor-priced donor. -/
theorem not_low (s : ℕ) : ¬ Row314LocalizedFootprints.LowDonors (partner s) := by
  unfold partner
  intro low
  rcases Row314LocalizedFootprints.lowDonors_subset low with cheap | inside
  · obtain ⟨gs, book, g, hg, eqn⟩ := cheap
    exact separate (List.all_eq_true.mp (cheap_rows book) g hg) s eqn
  · obtain ⟨rs, book, r, hr, eqn⟩ := inside
    exact separate (List.all_eq_true.mp (interior_rows book) r hr) s eqn

#print axioms partner_eq
#print axioms not_foot
#print axioms not_low
end CollatzConjecture.Row314M331PartnerOffBooks
