import Collatz.Community.Ledger.NativeLowerDepthSource
import Collatz.Community.Ledger.Lower16OwnerFirstBook
namespace CollatzConjecture.Lower16OwnerDeletion
open Lower16SiblingPaths (B)
open Lower16SiblingPrice (O stock)
open NativeUpperPathAPI (value)
open Row314CommonRank (Paid parent Guard)
open HeavyLockOriginalPrice (Mark)
open Row314GraphModularAvoid (In)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def Discharged (z : ℕ) := ∀ {h},parent h=O z → Guard h → Paid (stock ThreeRow224Closed.scale) h

theorem no_mark {extra : ℕ→Prop} {z : ℕ} (paid : Discharged z) : ¬Mark extra (value B z) :=by
  rintro ⟨_,h,guard,res,five,term,_⟩
  have keep : Lower16LockPhysical.Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,yes⟩
    · omega
    · exact yes
  have locked : In Lower16LockData.target (value B z) :=by
    dsimp [In,Lower16LockData.target,B,value];omega
  obtain ⟨q,eq,owner⟩:=Lower16NodeShape.selected five term locked keep
  have same : z=q :=by dsimp [B,value] at eq;omega
  subst q
  exact res.2.2.2.1 (paid owner guard)

theorem no_callback {h z : ℕ} (eq : parent h=value B z) (paid : Discharged z) : ¬Callback h :=by
  intro cb
  have deep : 65536 ∣ NativeLowerDepthSource.E (parent h) :=by
    rw [eq];dsimp [NativeLowerDepthSource.E,B,value];omega
  rcases NativeLowerDepthSource.split cb deep with ⟨covered,_⟩|⟨mark,_⟩
  · have addr:=NativeLowerDepthSource.address covered
    rw [eq] at addr
    have fixed : value B z %191102976=113168530 :=by dsimp [B,value];omega
    rw [fixed] at addr
    exact (by decide +kernel : (191102976,113168530)∉NativeLowerDepthTerminals.charts) addr
  · rw [eq] at mark
    exact no_mark paid mark

theorem first {h z : ℕ} (hit : Lower16OwnerFirstBook.covered z=true) (eq : parent h=value B z) : ¬Callback h :=
  no_callback eq (fun owner guard=>Lower16OwnerFirstBook.sound hit owner guard)
#print axioms no_mark
#print axioms no_callback
#print axioms first
end CollatzConjecture.Lower16OwnerDeletion
