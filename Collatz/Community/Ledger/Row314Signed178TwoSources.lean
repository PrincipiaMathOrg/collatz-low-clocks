import Collatz.Community.Ledger.Row314Signed178Original

namespace CollatzConjecture.Row314Signed178TwoSources
open Row314RunOneSourceOriginalClient (Witness)
open Row314ExactRunAddresses (SignedRow d h)
open Row314SignedOriginalPortfolio (Buyer)
open Row314Signed155Catalogue (Original)

def tables (whole30 : ∀ t, Witness (Row314Exact30OriginalClient.source t))
    (whole32 : ∀ n, Witness (Row314Shared32Original.source n)) :
    Row314Signed178Original.SourceTables where
  exact30 := whole30
  exact32 t := by
    have eqn : Row314Shared32Original.source (2*t) =
        104845689586796338 + 1038800993736720384*t := by unfold Row314Shared32Original.source; omega
    exact eqn ▸ whole32 (2*t)
  exact33 t := by
    have eqn : Row314Shared32Original.source (3+4*t) =
        1663047180191876914 + 2077601987473440768*t := by unfold Row314Shared32Original.source; omega
    exact eqn ▸ whole32 (3+4*t)
  shared34 t := by
    have eqn : Row314Shared32Original.source (1+4*t) =
        624246186455156530 + 2077601987473440768*t := by unfold Row314Shared32Original.source; omega
    exact eqn ▸ whole32 (1+4*t)

theorem physical (earlier : Row314Signed155Catalogue.Buyers)
    (whole30 : ∀ t, Witness (Row314Exact30OriginalClient.source t))
    (whole32 : ∀ n, Witness (Row314Shared32Original.source n))
    (r : SignedRow) (mem : r ∈ Row314Signed178Original.rows) {u a b : Nat}
    (first : 107+729*u=d r*a) (odd : a%2=1) (second : 1+a=h r*(2*b+1)) :
    Original (Buyer u) :=
  Row314Signed178Original.physical earlier (tables whole30 whole32) r mem first odd second

#print axioms tables
#print axioms physical
end CollatzConjecture.Row314Signed178TwoSources
