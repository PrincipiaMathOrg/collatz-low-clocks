import Collatz.Community.Ledger.Lower16NodeShape
import Collatz.Community.Ledger.Lower16SiblingPrice
import Collatz.Community.Ledger.HeavyLockOriginalPrice
namespace CollatzConjecture.Lower16SiblingWallet
open Lower16SiblingPaths (B D F)
open NativeUpperPathAPI (Form value Q)
open Row314OwnTwoLift (OwnOne)
open Row314CommonRank (Below parent)
open Row314CompFiveLocate (pick)
open HeavyLockOriginalPrice (Mark cost)
open Row314EnvelopeFootprintBatch (Node)
open Row314GraphModularAvoid (In)
set_option maxRecDepth 55000
set_option maxHeartbeats 12000000

def contains (a s : ℕ) (n : Node) := n.edges.any (fun e=>decide
  (e.prior=none ∧ e.gate.form.constant=a ∧ e.gate.form.slope=s))

theorem bare {a s u : ℕ} (ok : (Row314CompFiveGraph.book.get 1156).any (contains a s)=true) :
    Row314CompFiveGraph.Used 1156 u (a+s*u) :=by
  cases eqn : Row314CompFiveGraph.book.get 1156 with
  | none => simp [eqn] at ok
  | some n =>
    rw [eqn] at ok
    obtain ⟨e,mem,tag⟩:=List.any_eq_true.mp ok
    obtain ⟨prior,cc,ss⟩:=of_decide_eq_true tag
    have used : Row314CompFiveGraph.Used 1156 u (ThreeHeightSixGateCertificates.value e.gate.form u) :=
      .primitive eqn mem prior
    simpa only [ThreeHeightSixGateCertificates.value,cc,ss] using used
theorem primitives (z : ℕ) :
    Row314CompFiveGraph.Used 1156 (56740+131072*z) (value D z) ∧
    Row314CompFiveGraph.Used 1156 (56740+131072*z) (value F z) :=by
  have d:=bare (u:=56740+131072*z) (a:=16490258578) (s:=38654705664) (by decide +kernel)
  have f:=bare (u:=56740+131072*z) (a:=2061282322) (s:=4831838208) (by decide +kernel)
  constructor
  · convert d using 1 <;> unfold D value <;> ring
  · convert f using 1 <;> unfold F value <;> ring
theorem siblings {extra : ℕ→Prop} {z : ℕ} (mark : Mark extra (value B z)) :
    Mark extra (value D z) ∧ Mark extra (value F z) :=by
  obtain ⟨_,h,guard,res,five,hit,_⟩:=mark
  have keep : Lower16LockPhysical.Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,yes⟩
    · omega
    · exact yes
  have locked : In Lower16LockData.target (value B z) :=by
    dsimp [In,Lower16LockData.target,B,value];omega
  obtain ⟨k,q,picked,index,param,eq,owner⟩:=Lower16NodeShape.source five hit locked keep
  change 2223208050643090+5135673858195456*z=_ at eq
  have ez : z=k :=by omega
  subst k
  obtain ⟨old,sel,_,bound⟩:=hit
  rw [picked] at sel
  cases sel
  obtain ⟨d,f⟩:=primitives z
  have fees:=Lower16SiblingPrice.fits (L:=ThreeRow224Closed.scale) owner guard
  have wrap {c : ℕ} (own : OwnOne c) (small : c<value B z)
      (used : Row314CompFiveGraph.Used 1156 (56740+131072*z) c)
      (hi : Lower16SiblingPrice.stock ThreeRow224Closed.scale (parent h)≤Lower16SiblingPrice.stock ThreeRow224Closed.scale c) : Mark extra c :=by
    refine ⟨own,h,guard,res,five,⟨q,picked,?_,small.le.trans bound⟩,hi⟩
    rw [index,param]
    exact used
  constructor
  · exact wrap (by dsimp [OwnOne,D,value];omega) (by dsimp [B,D,value];omega) d fees.1
  · exact wrap (by dsimp [OwnOne,F,value];omega) (by dsimp [B,F,value];omega) f fees.2

theorem pay {extra : ℕ→Prop} {r h : ℕ} (ok : Lower16SiblingPaths.accepts r h=true) (z : ℕ)
    (mark : Mark extra (value B (r+2^h*z))) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : Below (cost extra) P (value B (r+2^h*z))) : Q P (value B (r+2^h*z)) :=by
  classical
  let n:=r+2^h*z
  obtain ⟨md,mf⟩:=siblings mark
  have ask {c : ℕ} (used : Mark extra c) (pos : 0<c) (one : c%9=1) (small : c<value B n) : Q P c :=by
    apply below c pos one
    change cost extra c < cost extra (value B n)
    simpa only [show cost extra c=c from Row314CostlyTerminalLift.at_discount used,
      show cost extra (value B n)=value B n from Row314CostlyTerminalLift.at_discount mark] using small
  apply Lower16SiblingPaths.transfer inv ok z
  · exact ask md (by dsimp [D,value];omega) (by dsimp [D,value];omega) (by dsimp [D,B,value,n];omega)
  · exact ask mf (by dsimp [F,value];omega) (by dsimp [F,value];omega) (by dsimp [F,B,value,n];omega)
#print axioms primitives
#print axioms siblings
#print axioms pay
end CollatzConjecture.Lower16SiblingWallet
