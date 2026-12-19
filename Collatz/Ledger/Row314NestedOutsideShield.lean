import Collatz.Ledger.Row314NestedSiblingPurchases

namespace CollatzConjecture.Row314NestedOutsideShield
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootRank (Foot CompanionBook)
open Row314NestedSiblingPurchases (circuit3484 circuit3502)
open Row314CommonRank (parent)
open Row314NestedSiblingRule (Base Mark)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 80000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 4096

def clear (g : Gate) : Bool :=
  decide (Avoids circuit3484.caller.constant circuit3484.caller.slope g.form.slope (g.form.constant%g.form.slope)) &&
  decide (Avoids circuit3502.caller.constant circuit3502.caller.slope g.form.slope (g.form.constant%g.form.slope))

theorem registry {gs : List Gate} (member : CompanionBook gs) : gs.all clear=true := by
  cases member <;> decide +kernel

theorem outside3484 (t : ℕ) : ¬Foot (value circuit3484.caller t) := by
  rintro ⟨gs,book,g,member,con⟩
  have clear := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g member)).1
  exact (avoids_at (of_decide_eq_true clear) t) con

theorem outside3502 (t : ℕ) : ¬Foot (value circuit3502.caller t) := by
  rintro ⟨gs,book,g,member,con⟩
  have clear := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (registry book) g member)).2
  exact (avoids_at (of_decide_eq_true clear) t) con

/-- A surviving H1 caller outside the older Foot catalogue is on the actual
discounted branch for any choice of the costed residual-owner predicate. -/
theorem marked_of_outside {extra : ℕ → Prop} {h : ℕ}
    (cb : Row314CostlyTerminalLift.Callback (Base extra) (Mark extra) h)
    (off : ¬Foot (parent h)) : Mark extra (parent h) := by
  rcases cb with ⟨res,one⟩ | marked
  · have phase : (82+288*h)%576=82 := one.1
    rcases res.1 with ⟨_,sh⟩ | ⟨five,_⟩
    · exact (off (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sh))).elim
    · omega
  · exact marked

#print axioms outside3484
#print axioms outside3502
#print axioms marked_of_outside
end CollatzConjecture.Row314NestedOutsideShield
