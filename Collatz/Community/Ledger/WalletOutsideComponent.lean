import Collatz.Community.Ledger.WalletPrunedForest
import Collatz.Community.Ledger.WalletTwoPivotHelper
namespace CollatzConjecture.WalletOutsideComponent
open WalletPersistentCut (All Joined)
open WalletCutBuyer (Edges step)
open RayComponentCore (link)
open NativeUpperPathAPI (Form)
open WalletTwoPivotHelper (f)
def buyer : Form:=⟨27023769890578,21134460321792,30⟩
private def K (s : ℕ) : Prop:=¬1423∣s
private instance : DecidablePred K:=fun n=>inferInstanceAs (Decidable (¬1423∣n))
private theorem byTwo (s : ℕ) : K (2*s) ↔ K s :=by
  unfold K;rw [(by decide +kernel : Nat.Prime 1423).dvd_mul];simp
private theorem byThree (s : ℕ) : K (3*s) ↔ K s :=by
  unfold K;rw [(by decide +kernel : Nat.Prime 1423).dvd_mul];simp
private theorem before (fs : List Form) (n : ℕ) :
    All step (Joined (Edges (fs.map link)) id (link buyer).1 (link buyer).2) n id ↔
    All step (Joined (Edges ((fs.filter (fun f=>decide (K f.s))).map link)) id (link buyer).1 (link buyer).2) n id :=
  WalletPrunedForest.original byTwo byThree _ _ _ (by decide +kernel)

/-- Adding the same strictly affordable helper which breaks both signed zero
cuts makes no change at any finite horizon, even for an arbitrary other book. -/
theorem inert (fs : List Form) (n : ℕ) :
    All step (Joined (Edges ((f::fs).map link)) id (link buyer).1 (link buyer).2) n id ↔
    All step (Joined (Edges (fs.map link)) id (link buyer).1 (link buyer).2) n id :=by
  rw [before (f::fs) n,before fs n]
  have off:decide (K f.s)=false:=by decide +kernel
  rw [List.filter_cons,off];rfl
#print axioms inert
end CollatzConjecture.WalletOutsideComponent
