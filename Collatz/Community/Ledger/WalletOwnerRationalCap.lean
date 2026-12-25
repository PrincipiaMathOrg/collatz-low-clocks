import Collatz.Community.Ledger.WalletReversibleOwnerAudit
import Collatz.Community.Ledger.OriginalAllH2Owners
namespace CollatzConjecture.WalletOwnerRationalCap
open AffineMergeChecker (Aff)
open WalletReversibleOwner (run run_sound)
open Row314CommonRank (parent)
open OriginalMarkedOwner (Mark)
def owner : Aff := ⟨2098,2304⟩
def lower : Aff := ⟨443,486⟩
def upper : Aff := ⟨2655,2916⟩
private theorem lo : run owner (List.replicate 7 .step)=some lower :=by decide +kernel
private theorem hi : run owner.nine ((List.replicate 7 .step)++[.prior])=some upper :=by decide +kernel
private theorem inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
  (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)

/-- The last backwards step saves exactly one third of the upper seven-clock
representative on this entire physical height-two progression. -/
theorem formula (v : ℕ) :
    (ReachesOne (owner.eval v) ↔ ReachesOne (lower.eval v)) ∧
    (ReachesOne (9*owner.eval v-1) ↔ ReachesOne (upper.eval v)) ∧
    64*upper.eval v+18=81*owner.eval v ∧ lower.eval v≤upper.eval v :=by
  refine ⟨run_sound inv v lo,?_,?_,?_⟩
  · simpa only [Aff.eval_nine owner (by decide : 1≤owner.a) v] using run_sound inv v hi
  all_goals dsimp [owner,upper,lower,Aff.eval];omega

theorem witness {extra : ℕ→Prop} {c : ℕ} (marked : Mark extra c) :
    ∃ h n, Row314CostedPointed.terminal h c ∧ 0<n ∧ 64*n+18≤81*parent h ∧ ¬ReachesOne n :=by
  obtain ⟨h,_,_,five,used,_,bad⟩:=OriginalAllH2Owners.owner marked
  let v:=h/8
  have eq : parent h=owner.eval v :=by dsimp [parent,owner,Aff.eval,v];omega
  obtain ⟨left,right,size,small⟩:=formula v
  rw [eq] at bad
  rcases bad with l|r
  · exact ⟨h,lower.eval v,used,by dsimp [lower,Aff.eval];omega,by rw [eq];omega,fun hit=>l (left.mpr hit)⟩
  · exact ⟨h,upper.eval v,used,by dsimp [upper,Aff.eval];omega,by rw [eq];exact size.le,fun hit=>r (right.mpr hit)⟩

theorem six {extra : ℕ→Prop} {c : ℕ} (marked : Mark extra c)
    (geometry : ∀ h,Row314CostedPointed.terminal h c → 2*parent h≤9*c+2) :
    ∃ n,0<n ∧ 128*n≤729*c+126 ∧ n<6*c ∧ ¬ReachesOne n :=by
  obtain ⟨h,n,used,pos,size,bad⟩:=witness marked
  have r:=geometry h used
  have row:=marked.1.1
  exact ⟨n,pos,by omega,by omega,bad⟩
#print axioms formula
#print axioms witness
#print axioms six
end CollatzConjecture.WalletOwnerRationalCap
