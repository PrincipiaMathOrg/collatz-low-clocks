import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314CompFiveHelperAudit
import Collatz.Community.Ledger.Row314CompFiveLocateAvoidChapter1

namespace CollatzConjecture.Row314BatchHelperAvoid

open Row314GraphModularAvoid (In)
open Row314CompFiveBadResidues (helper)
open Row314CompFiveLocate (pick)

theorem selected_avoids {t c : ℕ} {z : Row314EnvelopeLocate.Contact}
    (selection : pick t = some z)
    (used : Row314CompFiveGraph.Used z.index z.parameter c) : ¬ In helper c :=
  Row314GraphModularAvoid.safe Row314CompFiveHelperAudit.audit used
    (Row314CompFiveLocateAvoid.pick_helper_safe t selection)

theorem not_discounted {c : ℕ} (phase : In helper c) :
    ¬ Row314BatchPointed.Discounted c := by
  rintro ⟨_,h,_,_,_,⟨z,selected,used,_⟩,_⟩
  exact (selected_avoids selected used) phase

theorem of_cofactor {q : ℕ} (phase : q % 268435456 = 144327825) :
    ¬ Row314BatchPointed.Discounted (82 + 576*q) := by
  apply not_discounted
  change (82 + 576*q) % 154618822656 = 83132827282 % 154618822656
  omega

theorem first (t : ℕ) :
    ¬ Row314BatchPointed.Discounted (46004923156114 + 300578991243264*t) := by
  apply not_discounted
  change (46004923156114 + 300578991243264*t) % 154618822656 =
    83132827282 % 154618822656
  omega

theorem second (t : ℕ) :
    ¬ Row314BatchPointed.Discounted (146197920237202 + 300578991243264*t) := by
  apply not_discounted
  change (146197920237202 + 300578991243264*t) % 154618822656 =
    83132827282 % 154618822656
  omega

#print axioms of_cofactor

end CollatzConjecture.Row314BatchHelperAvoid
