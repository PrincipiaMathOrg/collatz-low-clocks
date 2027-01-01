import Collatz.Community.Ledger.WalletLocalRay29Receipts
import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Row314CertifiedBudgetRank
namespace CollatzConjecture.WalletLocalRay29Paid
open WalletLocalGermTickets WalletLocalRay29Receipts
open AffineMergeChecker
open Row314CertifiedBudgetRank (Supports)
open Row314CriticalOriginal (old)
open Row314Ray29Transfer (B)

theorem finance {P : ℕ→Prop} (d : Aff) (t : ℕ) (p : 1≤d.a) (r : Ray29SecondPool.Ready d.a d.s)
    (low : Row314CommonRank.Below old P (B t)) :
    P (d.eval t) ↔ P (d.nine.eval t) :=by
  obtain ⟨fl,res,nr,lt⟩:=r t
  rw [Aff.eval_nine d p]
  exact Row314PositiveFloor.cheap (P:=P) (M:=old (B t)) (x:=B t) (c:=d.eval t)
    low ⟨res,nr,fl⟩ lt (Row314UnitContacts.price29 t).ge
theorem pay0 (k : ℕ) : Supports old (B (ray29_0.R k)) (old (B (ray29_0.R k))) :=by
  intro P inv low
  have l:=ray29_0.grant inv k (finance ray29_0.d1 (ray29_0.R k) (by decide +kernel) r0 low)
  rw [Aff.eval_nine ray29_0.b (by decide +kernel)] at l
  exact l
#print axioms pay0
theorem pay1 (k : ℕ) : Supports old (B (ray29_1.R k)) (old (B (ray29_1.R k))) :=by
  intro P inv low
  have l:=ray29_1.grant inv k (finance ray29_1.d1 (ray29_1.R k) (by decide +kernel) r1 low)
  rw [Aff.eval_nine ray29_1.b (by decide +kernel)] at l
  exact l
#print axioms pay1
theorem pay3 (k : ℕ) : Supports old (B (ray29_3.R k)) (old (B (ray29_3.R k))) :=by
  intro P inv low
  have l:=ray29_3.grant inv k (finance ray29_3.d1 (ray29_3.R k) (by decide +kernel) r3 low)
  rw [Aff.eval_nine ray29_3.b (by decide +kernel)] at l
  exact l
#print axioms pay3
theorem pay11 (k : ℕ) : Supports old (B (ray29_11.R k)) (old (B (ray29_11.R k))) :=by
  intro P inv low
  have l:=ray29_11.grant inv k (finance ray29_11.d1 (ray29_11.R k) (by decide +kernel) r11 low)
  rw [Aff.eval_nine ray29_11.b (by decide +kernel)] at l
  exact l
#print axioms pay11
theorem pay1841 (k : ℕ) : Supports old (B (ray29_1841.R k)) (old (B (ray29_1841.R k))) :=by
  intro P inv low
  have l:=ray29_1841.grant inv k (finance ray29_1841.d1 (ray29_1841.R k) (by decide +kernel) r1841 low)
  rw [Aff.eval_nine ray29_1841.b (by decide +kernel)] at l
  exact l
#print axioms pay1841
theorem pay11000161 (k : ℕ) : Supports old (B (ray29_11000161.R k)) (old (B (ray29_11000161.R k))) :=by
  intro P inv low
  have l:=ray29_11000161.grant inv k (finance ray29_11000161.d1 (ray29_11000161.R k) (by decide +kernel) r11000161 low)
  rw [Aff.eval_nine ray29_11000161.b (by decide +kernel)] at l
  exact l
#print axioms pay11000161
end CollatzConjecture.WalletLocalRay29Paid
