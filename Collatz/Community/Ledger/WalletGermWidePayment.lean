import Collatz.Community.Ledger.WalletGermThirtyOne
import Collatz.Community.Ledger.RayPackedReceipts
import Collatz.Community.Ledger.Ray40HelperPrice
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
namespace CollatzConjecture.WalletGermWidePayment
open RayPacked
open RayPackedStock (Ready)
open WalletLocalGermTickets.ray40wide
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open AffineMergeChecker
set_option maxHeartbeats 6000000
set_option maxRecDepth 45000

private def r0 : Entry := I .b13824_12978Path 5 65 4 234097211023
private def r73 : Entry := I .b41472_33508Path 0 70 2 826322968319

theorem donor1 : Ready d1.a d1.s :=by
  have a:r0.form.a=d1.a :=by decide +kernel
  have s:r0.form.s=d1.s :=by decide +kernel
  rw [←a,←s];exact r0.paid

theorem donor2 : Ready d2.a d2.s :=by
  have a:r73.form.a=d2.a :=by decide +kernel
  have s:r73.form.s=d2.s :=by decide +kernel
  rw [←a,←s];exact r73.paid

theorem original (t : ℕ) : Supports old (b.eval (R t)) (old (b.eval (R t))) :=by
  intro U inv below
  have finance (d : Aff) (p : 1≤d.a) (r : Ready d.a d.s) :
      U (d.eval (R t)) ↔ U (d.nine.eval (R t)) :=by
    obtain ⟨pos,unit,cheap⟩:=Ray40HelperPrice.old_priced (t:=R t) (c:=d.eval (R t)) (r _)
    rw [Aff.eval_nine d p]
    exact below _ pos unit cheap
  have paid:=grant inv t (finance d1 (by decide +kernel) donor1) (finance d2 (by decide +kernel) donor2)
  rwa [Aff.eval_nine b (by decide +kernel)] at paid

#print axioms original
end CollatzConjecture.WalletGermWidePayment
