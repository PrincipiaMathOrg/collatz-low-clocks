import Collatz.Community.Ledger.Row314InvariantMinima
import Collatz.Community.Ledger.Row314PairedOppositeThirdScaleClient

namespace CollatzConjecture.Row314InvariantMinimaClient
open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open Row314OriginalPriceWindow (FirstOpposite scale)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (Q source parent drops)
open TriplingFullHorizonResidual (Residual4)
open Row314InvariantMinima (Pair Fails Minimum)

/-- Every authentic Sparse disagreement is strictly more expensive in the Three rank
than the actual Three minimizer, even when it attains the Sparse minimum. -/
theorem strict_issuer {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {x s d : ℕ} (pair : Pair P x s) (pd : 0<d) (sd : S d) (bad : ¬Q P d) :
    old x < old d := by
  have phase := TriplingOneFamilySparseRequests.sparse_profile sd
  have fd : Fails P d := ⟨pd,by omega,bad⟩
  by_contra! reverse
  have also : Minimum P old d := ⟨fd,fun c h => reverse.trans (pair.three.best c h)⟩
  have a : Row314CriticalTransfer.Active old d := ⟨⟨pd,fd.2.1⟩,P,inv,Row314InvariantMinima.below also,bad⟩
  have other := (Row314CriticalOriginal.two_original a).1
  omega

/-- One differing positive label yields the two attained global minima, the least
opposite, and the actual original residual request it issues, on three common scales. -/
theorem witnesses {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {n : ℕ} (pn : 0<n) (diff : ¬(P n ↔ P 1)) :
    ∃ x s m, Pair P x s ∧ FirstOpposite P m ∧ m≤n ∧ m%2=1 ∧
      old x<2^1029*m ∧ m≤4*x-1 ∧ s<196609*m ∧ m≤4*s-1 ∧
      ∃ r∈paperRequests, ∃ t, source r t=m ∧ (∀ h, drops m h m=false) ∧
      let d := parent r t
      0<d ∧ S d ∧ Residual4 d ∧ V d=d ∧ old x<old d ∧ s≤d ∧
      d<196609*m ∧ d≤196608*m+212362 ∧ ¬Q P d ∧ m≤4*d-1 ∧
      ∃ i : Fin 1032, ∃ j : Fin 21, ∃ k : Fin 21,
        2^Nat.log2 m=scale x i ∧ scale x i=scale s j ∧ scale s j=scale d k := by
  obtain ⟨x,s,p,_⟩ := Row314InvariantMinima.witnesses inv pn diff
  obtain ⟨_,m,least,odd,wx,mx,vs,ms,_,ph,r,mem,t,src,live,pd,sd,rd,rank,_,low,cap,sharp,bad,up,scales⟩ :=
    Row314PairedOppositeThirdScaleClient.at_three_scales inv p.three.fail.1
      (Row314InvariantMinima.three_floor p) (Row314InvariantMinima.below p.three) p.three.fail.2.2
      p.sparse.fail.1 p.live (Row314InvariantMinima.below p.sparse) p.sparse.fail.2.2
  have order : m≤n := by by_contra! h; exact diff (least.2.2 n pn h)
  exact ⟨x,s,m,p,least,order,odd,wx,mx,ph ▸ vs,ms,r,mem,t,src,live,pd,sd,rd,rank,
    strict_issuer inv p pd sd bad,low,cap,sharp,bad,up,scales⟩

#print axioms strict_issuer
#print axioms witnesses
end CollatzConjecture.Row314InvariantMinimaClient
