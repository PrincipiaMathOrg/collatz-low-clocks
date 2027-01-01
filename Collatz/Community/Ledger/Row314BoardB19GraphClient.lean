import Collatz.Community.Ledger.Row314BoardB19ClosureCore
import Collatz.Community.Ledger.Row314BoardB19Mark

namespace CollatzConjecture.Row314BoardB19GraphClient
open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Mark Base)

/-- All B19-specific graph, catalogue, price and orbit calculations are checked
in this importing client. The named original relay and rooted interval supply
its two semantic hypotheses at the original mixed charge. -/
theorem closed (P extra : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (relay : ∀ {h}, Guard h → Base extra h → h%8=7 → P (parent h) → P (9*parent h-1) → False)
    (j : ℕ) (mark : Mark extra (Row314BoardB19Mark.buyer j))
    (funded : ∀ x : ℕ, 0<x → 393218*x ≤ Row314BoardB19Mark.buyer j → P x) : False :=
  Row314BoardB19ClosureCore.impossible Row314BoardB19IssuerClosed.complete P extra inv
    relay j mark funded

#print axioms closed
end CollatzConjecture.Row314BoardB19GraphClient
