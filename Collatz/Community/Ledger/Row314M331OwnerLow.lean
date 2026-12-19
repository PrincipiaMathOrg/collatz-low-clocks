import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314M331OwnerLow
open ThreeHeightSixGateCertificates (Form Gate)

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

private def separates (f : Form) : Bool :=
  let m := Nat.gcd 36691771392 f.slope
  decide (23186861362 % m ≠ f.constant % m)

private theorem separate {f : Form} (pass : separates f = true) (u : ℕ) :
    (23186861362 + 36691771392*u) % f.slope ≠ f.constant % f.slope := by
  intro same
  let m := Nat.gcd 36691771392 f.slope
  have d : m ∣ f.slope := Nat.gcd_dvd_right _ _
  have e : 36691771392 % m = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have both := congrArg (fun z => z % m) same
  change ((23186861362 + 36691771392*u) % f.slope) % m = (f.constant % f.slope) % m at both
  rw [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d] at both
  apply (of_decide_eq_true pass)
  simpa [Nat.add_mod, Nat.mul_mod, e] using both

private theorem cheap_rows {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all (fun g => separates g.form) = true := by
  cases book <;> decide +kernel

private theorem interior_rows {rs : List Row314FootInterior.Receipt}
    (book : Row314JointInterior.PathData rs) :
    rs.all (fun r => separates r.gate.form) = true := by
  cases book <;> decide +kernel

/-- No member of this whole M331 owner ray belongs to the original four-part LowDonors. -/
theorem no_low (s : ℕ) :
    ¬ Row314LocalizedFootprints.LowDonors (23186861362 + 36691771392*s) := by
  intro low
  rcases Row314LocalizedFootprints.lowDonors_subset low with cheap | inside
  · obtain ⟨gs,book,g,hg,eqn⟩ := cheap
    exact separate (List.all_eq_true.mp (cheap_rows book) g hg) s eqn
  · obtain ⟨rs,book,r,hr,eqn⟩ := inside
    exact separate (List.all_eq_true.mp (interior_rows book) r hr) s eqn

end CollatzConjecture.Row314M331OwnerLow
