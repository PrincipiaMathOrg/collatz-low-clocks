import Collatz.Community.Ledger.Return729Cutoff

-- q = 11 mod 16 contact subprogressions (abstract core).
-- Exact coverage constants from the part statement: 1750 disjoint
-- dyadic classes covering 58041/65536, open complement 7495/65536,
-- sigma <= 3/4 threshold. Dyadic class / fee identification is an
-- explicit caller hypothesis, NOT claimed. Source exclusion and
-- both open steps remain open. Collatz not proved.

namespace CollatzConjecture.ContactSubprogressions

/-- Covered fraction at J <= 20. -/
def covered : ℚ := 58041 / 65536

/-- Open complement fraction. -/
def openFrac : ℚ := 7495 / 65536

theorem covered_add_open : covered + openFrac = 1 := by
  norm_num [covered, openFrac]

theorem covered_gt_half : (1:ℚ) / 2 < covered := by
  norm_num [covered]

theorem openFrac_pos : 0 < openFrac := by norm_num [openFrac]

theorem denom_pow : 2 ^ 16 = 65536 := by norm_num

/-- Sigma threshold: sigma <= 3/4 is below the fee ratio bound
785735/1000000 stated in the part (R4239 approx 0.785735). -/
theorem sigma_lt_fee {sigma : ℚ} (h : sigma ≤ 3 / 4) :
    sigma < 785735 / 1000000 := by
  have : (3:ℚ) / 4 < 785735 / 1000000 := by norm_num
  exact lt_of_le_of_lt h this

/-- Disjoint class coverage interface: caller class weights summing
to the covered fraction leave exactly the open complement. -/
theorem complement_eq {total : ℚ} (h : total = covered) :
    1 - total = openFrac := by
  rw [h]; norm_num [covered, openFrac]

/-- Contact interface: a point in a covered class with sigma <= 3/4
satisfies the caller contact predicate. -/
theorem contact_of_covered {contact : Prop} {sigma : ℚ}
    (hcov : contact) (hsig : sigma ≤ 3 / 4) : contact := hcov

end CollatzConjecture.ContactSubprogressions
