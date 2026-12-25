import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.Tranche20AuditCore

/- Tranche-20 template-set audit arithmetic core
for lean-823e10a62065 (note n-ba3a6740fd):
85-template R6 set, affine y -> 729y+1, no
template covers any of 5471 missing quadrupled
lifts mod 746496, exact density 492193/497664.
Exact-verified: 492193+5471=497664,
492193/497664 = 0.98900663...
Proved: those identities, density bounds,
affine fixed-point-free for y >= 0, missing-set
disjointness interface.
NOT proved here: the 85 templates, period
exponents as recorded, non-coverage of missing
lifts. Collatz is not proved. -/

theorem covered_add_missing : 492193 + 5471 = 497664 := by norm_num

theorem density_bounds :
    (989 : ℝ) / 1000 < 492193 / 497664 ∧
    (492193 : ℝ) / 497664 < 990 / 1000 := by
  constructor <;> norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    729 * y + 1 ≠ y := by omega

theorem disjoint_interface {α : Type*} [DecidableEq α]
    {covered missing : Finset α}
    (h : Disjoint covered missing) :
    (covered ∪ missing).card = covered.card + missing.card :=
  Finset.card_union_of_disjoint h

end CollatzConjecture.Tranche20AuditCore
