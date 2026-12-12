import Collatz.Community.Ledger.OriginalEarlyPairPeriod
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff

/-! # Complete bounded decision for an earlier original pair

The unknown child is recovered from the lower contact and one residue
modulo 2^j. The upper clock on the child is forced. The numerical fee,
sparse status or actual paper rank can all be used as the input filter.
-/
namespace CollatzConjecture.OriginalEarlyPairDecision

open Function OriginalEarlyPairRigidity OriginalEarlyPairClockTransfer
open OneFamilyChainEndToEnd (V)
open private line size from Collatz.Community.Ledger.OriginalEarlyPairRigidity
local notation "T" => shortcutStep
set_option Elab.async false

def candidate (B i j : ℕ) (s : Bool) (q : Fin (2^j)) : ℕ :=
  let c:=q.val+1
  c+2^j*((T^[i] B-T^[j] (arm s c))/coeff j j s c)

theorem recover {B C i j : ℕ} {s : Bool} (cp : 0 < C)
    (low : T^[i] B=T^[j] (arm s C)) :
    ∃ q : Fin (2^j), candidate B i j s q=C := by
  let q : Fin (2^j):=⟨(C-1)%2^j,Nat.mod_lt _ (by positivity)⟩
  let t:=(C-1)/2^j
  let c:=q.val+1
  have form : C=c+2^j*t := by
    have h:=Nat.mod_add_div (C-1) (2^j)
    dsimp only [c,q,t];omega
  have h : T^[i] B=T^[j] (arm s c)+coeff j j s c*t := by
    rw [low,form];exact line (Nat.succ_pos _) le_rfl s t
  have pos:=(size (m:=j) le_rfl s c).1
  refine ⟨q,?_⟩
  change c+2^j*((T^[i] B-T^[j] (arm s c))/coeff j j s c)=C
  rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pos,←form]

def Has (G : ℕ→Prop) (m B : ℕ) : Prop :=
  ∃ C>0, G C ∧ ∃ i ≤ m, ∃ j ≤ m, ∃ k ≤ m, ∃ l ≤ m, ∃ s,
    Contacts B C i j k l s ∧ ¬Sync B (max i k)

def Checks (G : ℕ→Prop) (m B : ℕ) : Prop :=
  ∃ (i j k : Fin (m+1)) (s : Bool) (q : Fin (2^j.val)),
    let l:=j.val+k.val-i.val
    let C:=candidate B i j s q
    0 < C ∧ G C ∧ l ≤ m ∧
      T^[i.val] B=T^[j.val] (arm s C) ∧ T^[k.val] (arm true B)=T^[l] (arm (!s) C) ∧
      ¬Sync B (max i.val k.val)

theorem complete {B m : ℕ} (big : 20*(3^m*3^m) ≤ B) (G : ℕ→Prop) :
    Has G m B ↔ Checks G m B := by
  have pos : 0 < 20*((3:ℕ)^m*3^m) := by positivity
  constructor
  · rintro ⟨C,cp,g,i,ie,j,je,k,ke,l,le,s,hit,apart⟩
    have lag:=(clocks (pos.trans_le big) cp ie je ke le big hit).1
    obtain ⟨q,found⟩:=recover (B:=B) cp hit.low
    refine ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨k,by omega⟩,s,q,?_⟩
    dsimp only
    rw [found,show j+k-i=l by omega]
    exact ⟨cp,g,le,hit.low,hit.high,apart⟩
  · rintro ⟨i,j,k,s,q,cp,g,le,low,high,apart⟩
    exact ⟨_,cp,g,i,Nat.le_of_lt_succ i.isLt,j,Nat.le_of_lt_succ j.isLt,k,Nat.le_of_lt_succ k.isLt,_,le,s,⟨low,high⟩,apart⟩

/-- With a decidable filter this is a Boolean test over clocks and
binary words. Its search bounds do not grow with the magnitude of B. -/
def test (G : ℕ→Bool) (m B : ℕ) : Bool := by
  letI : Decidable (Checks (fun C=>G C=true) m B) := by unfold Checks Sync;infer_instance
  exact decide (Checks (fun C=>G C=true) m B)

theorem test_iff {B m : ℕ} (big : 20*(3^m*3^m) ≤ B) (G : ℕ→Bool) :
    test G m B=true ↔ Has (fun C=>G C=true) m B := by
  let _ : Decidable (Checks (fun C=>G C=true) m B) := by unfold Checks Sync;infer_instance
  unfold test
  exact decide_eq_true_iff.trans (complete big _).symm

/-- The criterion includes exactly the earlier original labels accepted
by the paper, regardless of how their rank was obtained. -/
theorem earlier {B m : ℕ} (big : 20*(3^m*3^m) ≤ B) :
    Has (fun C=>C%9=1 ∧ V C<V B) m B ↔ Checks (fun C=>C%9=1 ∧ V C<V B) m B := complete big _

#print axioms recover
#print axioms test_iff
#print axioms earlier
end CollatzConjecture.OriginalEarlyPairDecision
