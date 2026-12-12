import Collatz.Community.Ledger.OriginalEarlyPairHistoricalChecks
import Collatz.Community.Ledger.OriginalEarlyPairInverseClock

/-! # The tenth-horizon criterion on both tips of the earlier original pair

A last affordable point shortens each of the parent's two inverse searches
on the chosen subprogression. The smaller site remains fourth-residual,
and both sites retain the prescribed unique minimum pair of clocks.
-/
namespace CollatzConjecture.OriginalEarlyPairShortResidual
open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalEarlyPairMeetingWord (Descent survives)
open OriginalEarlyPairResidualTest (Arrival)
open OriginalEarlyPairHistoricalChecks (Checks)
open OriginalEarlyPairInverseClock (PaidAt)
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

/-- The affine edge fixes these first twelve trits of the larger input,
independently of the terminal residue or either ordinary meeting. -/
theorem edge_digits {B C : ℕ} (edge : OriginalTransientUpperCycleChart.Edge B C) :
    B ≡ 243469 [MOD 3^12] := by
  have zero : OriginalTransientUpperBankCore.Q ≡ 0 [MOD 3^12] := by decide +kernel
  have left : OriginalTransientUpperBankCore.A*B ≡ OriginalTransientUpperCycleChart.intercept [MOD 3^12] := by
    rw [show OriginalTransientUpperBankCore.A*B=OriginalTransientUpperBankCore.Q*C+OriginalTransientUpperCycleChart.intercept from edge.symm]
    simpa only [zero_mul,zero_add] using (zero.mul_right C).add_right OriginalTransientUpperCycleChart.intercept
  apply Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (3^12) OriginalTransientUpperBankCore.A)
  exact left.trans (by decide +kernel)

/-- The positive center ten agrees for exactly three ternary digits. No
positive center whose seed exclusion follows from size alone agrees even
for twelve digits. -/
theorem small_center_obstruction {B C : ℕ} (edge : OriginalTransientUpperCycleChart.Edge B C) :
    B ≡ 10 [MOD 27] ∧ ¬B ≡ 10 [MOD 81] ∧
      ∀ a : ℕ, 9*a-1<8*196609 → ¬B ≡ a [MOD 3^12] := by
  have high:=edge_digits edge
  have last : B ≡ 64 [MOD 81] := (high.of_dvd (by decide +kernel)).trans (by decide +kernel)
  refine ⟨(last.of_dvd (by decide : 27∣81)).trans (by decide),fun e=>(by decide : ¬64≡10 [MOD 81]) (last.symm.trans e),?_⟩
  intro a cheap agree
  have number : a%531441=243469 := agree.symm.trans high
  omega

/-- Both historical full-horizon arrivals are decided by the ordinary
inverse searches through one tenth of the larger input's bit length. -/
structure ShortTests (B : ℕ) : Prop where
  lower : Arrival B B ↔ PaidAt B B ((B.log2+1)/10)
  upper : Arrival B (OriginalSinglePairReduction.upper B) ↔
    PaidAt B (OriginalSinglePairReduction.upper B) ((B.log2+1)/10)

theorem ShortTests.residual {B : ℕ} (s : ShortTests B) (h : Checks B) :
    Residual4 B ↔ ¬PaidAt B B ((B.log2+1)/10) ∨ ¬PaidAt B (OriginalSinglePairReduction.upper B) ((B.log2+1)/10) := by
  rw [h.criterion,s.lower,s.upper]

private theorem raise {B x d e : ℕ} (room : d ≤ e) (p : PaidAt B x d) : PaidAt B x e := by
  obtain ⟨y,j,yp,fee,scope,hit⟩:=p
  exact ⟨y,j,yp,fee,scope.trans room,hit⟩

theorem cofinal (cz : WidePaidDiophantine.CZRational23) (r : ℕ) (late : 47219≤r) (L : ℕ) :
    ∃ C>L, ∃ B, Descent r B C ∧ Residual4 C ∧ Checks B ∧ ShortTests B := by
  obtain ⟨M,select⟩:=eventually_atTop.1 (OriginalEarlyPairInverseClock.together cz)
  obtain ⟨m,high,clear⟩:=OriginalTransientUpperJointBank.clear 1 (M+r+L+1000)
  have margin : r ≤ m := by omega
  have cutoff : L ≤ m := by omega
  obtain ⟨c,cp,small,word⟩:=OriginalEarlyPairForwardFloor.word_pair late
  have enough : 1000 ≤ m ∧ r ≤ m ∧ L ≤ m := by omega
  have tall : m < 2^(1000*m) := (show m<2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨X,floor,ternary,sites⟩:=OriginalVariableBinaryTerminalBlock.arrange (328+r) c 10 m cp small (by clear * - enough;omega) (by clear * - enough;omega)
  have population : 0<WidePaidEnumeration.count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega))
  have zero : X≡c [MOD 2^(328+r)] := by simpa only [Nat.mul_zero,Nat.add_zero] using (sites 0 population).2.1
  obtain ⟨P,initial,_,_,_,_,_,_,_⟩:=word zero
  have highP := (OriginalSeparatedCycleBlocks.bounds certified initial (by omega : 154≤X)).1
  obtain ⟨v,inside,no,shortUpper,shortLower⟩:=select m (by omega) X P floor ternary (floor.trans highP.le)
  let t:=OriginalTransientUpperBankCore.A*v
  let C:=X+WidePaidProgression.stride m*t
  obtain ⟨hi,addr,c3,tail⟩:=sites t inside
  change C<2^(1251*m) at hi
  change C ≡ 10 [MOD 3^(10*m-1)] at c3
  obtain ⟨B,edge,nearB,b16,c16,base,child,pre,_⟩:=word addr
  have same : B=P+WidePaidProgression.stride m*(OriginalTransientUpperBankCore.Q*v) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<OriginalTransientUpperBankCore.A)
    calc
      _ = OriginalTransientUpperBankCore.Q*C+OriginalTransientUpperCycleChart.intercept := edge.symm
      _ = (OriginalTransientUpperBankCore.Q*X+OriginalTransientUpperCycleChart.intercept)+
        OriginalTransientUpperBankCore.A*(WidePaidProgression.stride m*(OriginalTransientUpperBankCore.Q*v)) := by dsimp only [C,t];ring
      _ = _ := by rw [show OriginalTransientUpperBankCore.Q*X+OriginalTransientUpperCycleChart.intercept=OriginalTransientUpperBankCore.A*P from initial,Nat.mul_add]
  change PaidAt (P+WidePaidProgression.stride m*(OriginalTransientUpperBankCore.Q*v)) _ (1500*m) →
    PaidAt (P+WidePaidProgression.stride m*(OriginalTransientUpperBankCore.Q*v)) _ (100*m) at shortLower
  rw [←same] at shortLower shortUpper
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
  have ceiling : B+1≤2^(2+1251*m) := by
    rw [pow_add,show (2:ℕ)^2=4 by decide];have lim:=bounds.2;omega
  have capB : B.log2+1≤1500*m := by
    have room : B<2^(1500*m) := (Nat.lt_succ_self B).trans_le (ceiling.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact (Nat.log2_lt (by omega : B≠0)).mpr room
  have start : 1000*m≤B.log2 := (Nat.le_log2 (by omega : B≠0)).mpr (floor.trans ((Nat.le_add_right X (WidePaidProgression.stride m*t)).trans bounds.1.le))
  have small : 100*m≤(B.log2+1)/10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have shortened : ShortTests B :=
    ⟨⟨fun h=>raise small (shortLower (raise capB h)),raise (Nat.div_le_self ..)⟩,
     ⟨fun h=>raise small (shortUpper (raise (by omega : B.log2+1≤2000*m) h)),raise (Nat.div_le_self ..)⟩⟩
  have upperSize : (B+1).log2≤2000*m := by
    have le : B+1<2^(2000*m+1) := ceiling.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : B+1≠0)).mpr le)
  have bank:=OriginalEarlyPairResidualTest.bank_miss (by omega) edge c3 upperSize clear
  have both:=OriginalEarlyPairResidualTest.residual_iff_either pb floorB floorU bank
  have maxFee := (clock_room (by clear * - late;omega : 328 ≤ r) margin).trans_le (floor.trans (Nat.le_add_right X (WidePaidProgression.stride m*t)))
  change 2*3^(2*(r+328))<C at maxFee
  have parentFee : 2*3^(2*r)<B := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3)
    (by clear * -;omega : 2*r ≤ 2*(r+328)))).trans_lt (maxFee.trans bounds.1)
  have childFee : 2*3^(2*(328+r))<C := by rw [Nat.add_comm 328 r]; exact maxFee
  refine ⟨C,by clear * - enough above;omega,B,⟨sb,sc,pb,pc,bounds.1,?_,edge,
    OriginalTransientUpperCycleChart.Edge.lower edge nearB,OriginalTransientUpperCycleChart.Edge.upper edge nearB,
    OriginalRelativeMeetingWindow.first parentFee base,?_⟩,res,⟨floorB,floorU,bank,both⟩,shortened⟩
  · have l : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse sc
    have u : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse sb
    exact l.trans_lt (bounds.1.trans_eq u.symm)
  · rw [Nat.add_comm r 328]
    exact OriginalRelativeMeetingWindow.first childFee child

#print axioms small_center_obstruction
#print axioms ShortTests.residual
#print axioms cofinal
end CollatzConjecture.OriginalEarlyPairShortResidual
