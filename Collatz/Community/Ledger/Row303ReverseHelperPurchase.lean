import Collatz.Community.Ledger.Row303ReverseHelper

/-! # The row-303 reverse helper buys the fixed wallet (part lean-98c49503627d)

With `Row303ReverseHelper` (`helper t = 18235 + 20736 t`, `param t = 1801 + 2048 t`, both clocks,
`helper_fee`, `wallet_bound`): on every depth-8480 chart `3^4240 w = 1 + 2048 · param t` the helper's
literal old price is below `c v` (`price`), both ordinary contacts meet it (`support`), so
`Supports old (c v) (c v)` and the fixed `NewPurchase` hold, cofinally on the exact ray (`cofinal`). -/

namespace CollatzConjecture.Row303ReverseHelperPurchase
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old)
open Ray40OddAbsoluteBudget (c)
open Row314CertifiedBudgetRank (Supports)
open Row303ReverseHelper (helper param)
open private support_bridge from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate

private theorem fits_core {n D Q P W cv : ℕ} (metric : n ≤ D*(1+Q*W)) (wp : 0<W)
    (bound : 9*D*(Q+1) ≤ 32*P) (chart : 9*cv=27+32*(P*W)) : n<cv := by
  have aw : 1+Q*W ≤ (Q+1)*W := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h1 : 9*n ≤ 9*(D*((Q+1)*W)) :=
    Nat.mul_le_mul_left 9 (metric.trans (Nat.mul_le_mul_left D aw))
  have h2 : 9*(D*((Q+1)*W))=(9*D*(Q+1))*W := by ring
  have h3 : (9*D*(Q+1))*W ≤ (32*P)*W := Nat.mul_le_mul_right W bound
  have h4 : (32*P)*W=32*(P*W) := by ring
  omega

private theorem chart_core {cv T P : ℕ} (scale : 9*cv=32*T-5) (addr : T=1+P) :
    9*cv=27+32*P := by
  subst addr
  omega

private theorem size_core {a q u : ℕ} (hq : q=1+2048*u) (le : a ≤ 2+2048*u) : a ≤ 1+q := by
  omega

private theorem helper_le (t : ℕ) : helper t ≤ 2+2048*param t := by
  unfold helper param
  omega

/-- The price comparison for any per-helper rate `D` that fits the depth-4240 wallet. -/
theorem price_of_rate {D v w t : ℕ} (fee : ∀ s, old (helper s) ≤ D*helper s)
    (bound : 9*D*(3^4240+1) ≤ 32*4^4240) (wp : 0<w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*param t) : old (helper t)<c v := by
  have size : helper t ≤ 1+3^4240*w :=
    size_core q (helper_le t)
  have metric : old (helper t) ≤ D*(1+3^4240*w) :=
    (fee t).trans (Nat.mul_le_mul_left D size)
  exact fits_core metric wp bound
    (chart_core (Ray40OddAbsoluteBudget.scale_equation v) addr)

/-- The helper's literal old price is below the fixed wallet `c v`. -/
theorem price {v w t : ℕ} (wp : 0<w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*param t) : old (helper t)<c v :=
  price_of_rate Row303ReverseHelper.helper_fee Row303ReverseHelper.wallet_bound wp addr q

/-- `Supports old (c v) (c v)` and the fixed `NewPurchase` on the reverse-helper chart. -/
theorem support {v w t : ℕ} (wp : 0<w) (addr : terminal v=1+4^4240*w)
    (q : 3^4240*w=1+2048*param t) :
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨_,_,unit,_,pos⟩ := Row303ReverseHelper.helper_cheap t
  have paid : old (helper t)<c v := price wp addr q
  have buys : Supports old (c v) (c v) := by
    apply (support_bridge v (c v)).mp
    intro P inv below
    obtain ⟨firstLo,firstHi⟩ := Ray40IntervalGeometry.deep_endpoints (by decide : 0<4240) addr
    have loEq : shortcutStep^[33+2*4240] (buyer v)=2+2048*param t := by rw [firstLo,q]; ring
    have hiEq : shortcutStep^[33+2*4240] (9*buyer v-1)=5+6144*param t := by
      rw [firstHi,pow_succ' (3:ℕ) 4240,Nat.mul_assoc,q]
      ring
    obtain ⟨returnLo,returnHi⟩ := Ray40ElevenReturn.ordinary_return (param t)
    obtain ⟨endLo,endHi⟩ := Row303ReverseHelper.clocks t
    have lower := ((labels_of_meet inv (j:=0) loEq).trans (labels_of_meet inv (j:=0) returnLo)).trans
      (labels_of_meet inv endLo)
    have upper := ((labels_of_meet inv (j:=0) hiEq).trans (labels_of_meet inv (j:=0) returnHi)).trans
      (labels_of_meet inv endHi)
    exact lower.trans ((below _ pos unit paid).trans upper.symm)
  exact ⟨buys,(Ray40OddAbsoluteBudget.prepaid_fixed buys).2.2⟩

private theorem chart {q : ℕ} (hit : Nat.ModEq (2^22) q 3688449) : ∃ t, q=1+2048*param t := by
  change q%2^22=3688449%2^22 at hit
  norm_num at hit
  refine ⟨q/4194304,?_⟩
  unfold param
  omega

/-- The reverse-helper chart is cofinal on the exact depth-8480 ray. -/
theorem cofinal (N : ℕ) :
    ∃ v w t : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^4240*w ∧ w%2=1 ∧
      3^4240*w=1+2048*param t ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,rank,wp,addr,wodd,hit⟩ :=
    cofinal_dyadic (k:=4240) (m:=22) (r:=3688449) (by decide) (by decide) N
  obtain ⟨t,q⟩ := chart hit
  exact ⟨v,w,t,rank,wp,addr,wodd,q,(support wp addr q).2⟩

#print axioms price_of_rate
#print axioms price
#print axioms support
#print axioms cofinal
end CollatzConjecture.Row303ReverseHelperPurchase
