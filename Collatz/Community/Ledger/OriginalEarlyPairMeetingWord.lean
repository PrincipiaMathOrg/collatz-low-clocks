import Collatz.Community.Ledger.OriginalEarlyPairMeetingChart
import Collatz.Community.Ledger.OriginalExactClockRealization

/-! # Earlier sparse comparisons with two prescribed minimum clocks

The smaller input and its parent have genuine surviving row-zero sources.
On the smaller input, the centered block estimate additionally supplies
the full historical fourth residual.
-/
namespace CollatzConjecture.OriginalEarlyPairMeetingWord
open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalTransientUpperCycleTerminal (certified)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open private raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1500

private theorem clock_room {m r : ℕ} (deep : 328 ≤ r) (room : r ≤ m) :
    2*3^(2*(r+328))<2^(1000*m) := by
  calc
    _ ≤ 2*(2^2)^(2*(r+328)) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(2*(2*(r+328))+1) := by rw [←pow_mul,pow_succ];ring
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

/-- The child is arbitrarily large, both rank values are the literal
original sparse rank, and the two early contacts occur before the unique
minimum-sum ordinary contact on either pair. -/
private theorem at_scale {r m L : ℕ} (late : 47219 ≤ r) (margin : r ≤ m) (cutoff : L ≤ m)
    (F G : ℕ→Prop)
    (select : ∀ A, 2^(1000*m) ≤ A → A ≡ 10 [MOD 3^(10*m-1)] →
      ∃ t<WidePaidEnumeration.count m, F (A+WidePaidProgression.stride m*t))
    (finish : ∀ C, 154 ≤ C → C%144=10 → RowLive C → C.log2+1 ≤ 1251*m → F C → G C) :
    ∃ C>L, ∃ B, Descent r B C ∧ G C := by
  obtain ⟨c,cp,small,word⟩:=word_pair (by omega : 5 ≤ r) (OriginalPrescribedMeetingClock.prescribed r late)
  have enough : 1000 ≤ m ∧ r ≤ m ∧ L ≤ m := by omega
  have tall : m < 2^(1000*m) := (show m<2^m from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨A,floor,ternary,sites⟩:=OriginalVariableBinaryTerminalBlock.arrange (328+r) c 10 m cp small (by clear * - enough;omega) (by clear * - enough;omega)
  obtain ⟨t,inside,no⟩:=select A floor ternary
  let C:=A+WidePaidProgression.stride m*t
  obtain ⟨hi,addr,c3,tail⟩:=sites t inside
  change C<2^(1251*m) at hi
  change C ≡ 10 [MOD 3^(10*m-1)] at c3
  obtain ⟨B,edge,nearB,b16,c16,base,child⟩:=word addr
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
  have result:=finish C low pc liveC cap no
  have maxFee := (clock_room (by clear * - late;omega : 328 ≤ r) margin).trans_le (floor.trans (Nat.le_add_right A (WidePaidProgression.stride m*t)))
  change 2*3^(2*(r+328))<C at maxFee
  have parentFee : 2*3^(2*r)<B := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3)
    (by clear * -;omega : 2*r ≤ 2*(r+328)))).trans_lt (maxFee.trans bounds.1)
  have childFee : 2*3^(2*(328+r))<C := by rw [Nat.add_comm 328 r]; exact maxFee
  refine ⟨C,by clear * - enough above;omega,B,⟨sb,sc,pb,pc,bounds.1,?_,edge,
    OriginalTransientUpperCycleChart.Edge.lower edge nearB,OriginalTransientUpperCycleChart.Edge.upper edge nearB,
    OriginalRelativeMeetingWindow.first parentFee base,?_⟩,result⟩
  · have l : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse sc
    have u : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse sb
    exact l.trans_lt (bounds.1.trans_eq u.symm)
  · rw [Nat.add_comm r 328]
    exact OriginalRelativeMeetingWindow.first childFee child

/-- Arbitrarily large ordinary pairs with the exact earlier sparse comparison. -/
theorem cofinal (r : ℕ) (late : 47219 ≤ r) (L : ℕ) : ∃ C>L, ∃ B, Descent r B C := by
  have select (m : ℕ) (hm : 1000 ≤ m) (A : ℕ) (_ : 2^(1000*m) ≤ A) (_ : A≡10 [MOD 3^(10*m-1)]) :
      ∃ t<WidePaidEnumeration.count m, True :=
    ⟨0,(by positivity : 0<(2:ℕ)^(200*m)).trans_le (WidePaidEnumeration.count_lower (by omega)),trivial⟩
  let m:=r+L+1000
  have hm : 1000 ≤ m := by dsimp [m];omega
  obtain ⟨C,large,B,pair,_⟩:=at_scale (m:=m) (L:=L) late (by dsimp [m];omega) (by dsimp [m];omega)
    (fun _=>True) (fun _=>True) (select m hm) (by simp)
  exact ⟨C,large,B,pair⟩

/-- The same construction places the smaller label in the literal historical
fourth residual, using the project's rational two-prime estimate. -/
theorem cofinal_residual (cz : WidePaidDiophantine.CZRational23) (r : ℕ) (late : 47219 ≤ r) (L : ℕ) :
    ∃ C>L, ∃ B, Descent r B C ∧ Residual4 C := by
  obtain ⟨M,scale⟩:=eventually_atTop.1 (OriginalExactClockRealization.uniform cz)
  let m:=M+r+L
  obtain ⟨C,large,B,pair,res⟩:=at_scale (m:=m) (L:=L) late (by dsimp [m];omega) (by dsimp [m];omega)
    (fun C=>OriginalTwelveJointResidual.NoUpper C (2000*m)) (fun C=>Residual4 C) (scale m (by dsimp [m];omega))
    (fun C low phase live cap no=>OriginalJointReturnResidual.scaled low (le_refl C) phase live cap (D:=0) (by omega) rfl no)
  exact ⟨C,large,B,pair,res⟩

#print axioms cofinal
#print axioms cofinal_residual
end CollatzConjecture.OriginalEarlyPairMeetingWord
