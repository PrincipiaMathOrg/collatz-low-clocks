import Collatz.Community.Ledger.Row314OriginalWallet

/-!
# Old-wallet two-helper join interface (ray 40)

At a live buyer `B` whose predecessors are settled below the present rank,
two helpers `d e` (positive, `≡ 1 mod 9`) whose OLD prices are below the old
price of `B`, together with a join step `Q P d → Q P e → Q P B`, pay `B`.

Proof: if `B` failed, `failed_retains` says its present budget is the old one
(`previous B = old B`); then each helper's present rank is at most
`2 * old + 1 < 2 * old B + 1 = rank B` (`B` is live, so protected), so the
induction hypothesis already gives `Q P d` and `Q P e`. This is
`Row314OriginalWallet.pay_if_original`; the old price stays separate from the
rank certificate.
-/

namespace CollatzConjecture.Ray40OldWalletJoin
open Row314ResidualBuyerRank (rank Live)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

/-- present rank of any helper whose old price is below the old price of a live buyer
    whose present budget is the old one -/
theorem rank_lt_of_old {B d : ℕ} (live : Live B) (retained : previous B=old B)
    (cheap : old d<old B) : rank d<rank B := by
  have hB : rank B=2*previous B+1 :=
    Row314CertifiedBudgetRank.at_protected (W:=previous) (M:=fun c => ¬Live c) (not_not_intro live)
  have hd : rank d≤2*previous d+1 := Row314CertifiedBudgetRank.ceiling previous _ d
  have po : previous d≤old d := Row314PrepaidRank.le_old old d
  omega

/-- two-helper join through the original wallet -/
theorem join {B d e : ℕ} {P : ℕ → Prop} (live : Live B) (below : Below rank P B)
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (dp : 0<d) (ep : 0<e) (du : d%9=1) (eu : e%9=1)
    (dold : old d<old B) (eold : old e<old B)
    (step : Q P d → Q P e → Q P B) : Q P B :=
  Row314OriginalWallet.pay_if_original inv
    (fun retained below' => step (below' d dp du (rank_lt_of_old live retained dold))
      (below' e ep eu (rank_lt_of_old live retained eold))) below

#print axioms join
end CollatzConjecture.Ray40OldWalletJoin
