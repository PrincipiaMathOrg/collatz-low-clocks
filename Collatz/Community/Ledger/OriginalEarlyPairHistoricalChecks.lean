import Collatz.Community.Ledger.OriginalEarlyPairForwardFloor
import Collatz.Community.Ledger.OriginalEarlyPairResidualTest

/-! # The four historical tests on the same prescribed-clock reduction

At cofinally many actual sparse parents the lower and upper forward checks
and the upper bank all fail. The smaller label is fourth-residual. The only
remaining condition on the parent is failure of at least one literal inverse
search at its full binary horizon.
-/
namespace CollatzConjecture.OriginalEarlyPairHistoricalChecks
open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalEarlyPairMeetingWord (Descent survives)
open OriginalEarlyPairResidualTest (Arrival)
open OriginalTransientUpperCycleTerminal (certified)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open ResistantTwoBlockNative (forwardCheck)
open private raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private clock_room from Collatz.Community.Ledger.OriginalEarlyPairMeetingWord
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1500

structure Checks (B : ℕ) : Prop where
  lower_forward : forwardCheck B B=false
  upper_forward : forwardCheck B (upper B)=false
  upper_bank : TriplingExactWordDecision.bank B (6*B-1)=false
  criterion : Residual4 B ↔ ¬Arrival B B ∨ ¬Arrival B (upper B)

/-- All statements concern the same original sparse reduction, and the
minimum total ordinary clocks on its two labels are fixed before choosing
the numerical lower bound. -/
theorem cofinal (cz : WidePaidDiophantine.CZRational23) (r : ℕ) (late : 47219≤r) (L : ℕ) :
    ∃ C>L, ∃ B, Descent r B C ∧ Residual4 C ∧ Checks B := by
  obtain ⟨M,select⟩:=eventually_atTop.1 (OriginalExactClockRealization.uniform cz)
  obtain ⟨m,high,clear⟩:=OriginalTransientUpperJointBank.clear 1 (M+r+L+1000)
  have margin : r ≤ m := by omega
  have cutoff : L ≤ m := by omega
  obtain ⟨c,cp,small,word⟩:=OriginalEarlyPairForwardFloor.word_pair late
  have enough : 1000 ≤ m ∧ r ≤ m ∧ L ≤ m := by omega
  have tall : m < 2^(1000*m) := (show m<2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨A,floor,ternary,sites⟩:=OriginalVariableBinaryTerminalBlock.arrange (328+r) c 10 m cp small (by clear * - enough;omega) (by clear * - enough;omega)
  obtain ⟨t,inside,no⟩:=select m (by omega) A floor ternary
  let C:=A+WidePaidProgression.stride m*t
  obtain ⟨hi,addr,c3,tail⟩:=sites t inside
  change C<2^(1251*m) at hi
  change C ≡ 10 [MOD 3^(10*m-1)] at c3
  obtain ⟨B,edge,nearB,b16,c16,base,child,pre,_⟩:=word addr
  have above : m<C := tall.trans_le (floor.trans (Nat.le_add_right ..))
  have low : 154 ≤ C := by clear * - above enough;omega
  have bounds:=OriginalSeparatedCycleBlocks.bounds certified edge low
  have c9 : C%9=1 := c3.of_dvd (pow_dvd_pow 3 (by clear * - enough;omega : 2 ≤ 10*m-1))
  have b9:=certified.admitted edge
  have pc : C%144=10 := by clear * - c9 c16;omega
  have pb : B%144=10 := by clear * - b9 b16;omega
  have sizeC : rowSource C<2^(1251*m+4) := by
    clear * - hi;rw [pow_add];unfold rowSource;omega
  have sizeB : rowSource B<2^(1251*m+4) := by
    have upperB:=bounds.2;clear * - hi upperB;rw [pow_add];unfold rowSource;omega
  have eqn:=raw_return certified edge nearB r (by clear * - late;omega)
  change T^[(328+r)+2] (rowSource C)=T^[r+2] (rowSource B) at eqn
  change 2^(1000*m+109-(328+r))∣T^[(328+r)+2] (rowSource C)+1 at tail
  have liveC := survives (by clear * - low;omega : 0<C) child sizeC tail (by clear * - enough;omega) (by clear * - enough;omega)
  have liveB := survives (by clear * - low bounds;omega : 0<B) base sizeB (eqn ▸ tail) (by clear * - enough;omega) (by clear * - enough;omega)
  have sb:=membership (C:=B) (by clear * - low bounds;omega) pb liveB
  have sc:=membership low pc liveC
  have cap : C.log2+1 ≤ 1251*m := (Nat.log2_lt (by clear * - low;omega : C≠0)).mpr hi
  have res:=OriginalJointReturnResidual.scaled low (le_refl C) pc liveC cap (D:=0) (by omega) rfl no
  have blo : 154≤B := low.trans bounds.1.le
  have floorB:=OriginalEarlyPairForwardFloor.forward_miss blo pb liveB base.meet pre
  have floorU:=OriginalRowZeroInheritedCallback.forward_miss blo pb liveB
  have upperSize : (B+1).log2≤2000*m := by
    have size : B+1≤4*2^(1251*m) := by have lim:=bounds.2;omega
    have power : 4*2^(1251*m) = 2^(2+1251*m) := by rw [pow_add];rfl
    rw [power] at size
    have le : B+1<2^(2000*m+1) := size.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : B+1≠0)).mpr le)
  have bank:=OriginalEarlyPairResidualTest.bank_miss (by omega) edge c3 upperSize clear
  have both:=OriginalEarlyPairResidualTest.residual_iff_either pb floorB floorU bank
  have maxFee := (clock_room (by clear * - late;omega : 328 ≤ r) margin).trans_le (floor.trans (Nat.le_add_right A (WidePaidProgression.stride m*t)))
  change 2*3^(2*(r+328))<C at maxFee
  have parentFee : 2*3^(2*r)<B := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3)
    (by clear * -;omega : 2*r ≤ 2*(r+328)))).trans_lt (maxFee.trans bounds.1)
  have childFee : 2*3^(2*(328+r))<C := by rw [Nat.add_comm 328 r]; exact maxFee
  refine ⟨C,by clear * - enough above;omega,B,⟨sb,sc,pb,pc,bounds.1,?_,edge,
    OriginalTransientUpperCycleChart.Edge.lower edge nearB,OriginalTransientUpperCycleChart.Edge.upper edge nearB,
    OriginalRelativeMeetingWindow.first parentFee base,?_⟩,res,⟨floorB,floorU,bank,both⟩⟩
  · have l : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse sc
    have u : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse sb
    exact l.trans_lt (bounds.1.trans_eq u.symm)
  · rw [Nat.add_comm r 328]
    exact OriginalRelativeMeetingWindow.first childFee child

#print axioms cofinal
end CollatzConjecture.OriginalEarlyPairHistoricalChecks
