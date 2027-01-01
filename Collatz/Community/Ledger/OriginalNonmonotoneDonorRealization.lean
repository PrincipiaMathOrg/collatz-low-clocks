import Collatz.Community.Ledger.OriginalNonmonotoneDonorCenter
import Collatz.Community.Ledger.OriginalFundedWordTransfer
import Collatz.Community.Ledger.OriginalPositiveCenterAdvancedDonorBarrier

/-! # Two funded original components above a one-edge decreasing tree

On cofinally many genuine sparse parents, a pair of fixed ordinary words
pays for both original orbit components. The complete tree of decreasing
odd-block/halving-tail ancestors of the terminal has a single edge.
-/
namespace CollatzConjecture.OriginalNonmonotoneDonorRealization

open Function
open OriginalNonmonotoneDonorCenter
open OriginalDecreasingBlockTree (Path State)
open OriginalOddEvenDonorTree (Walk)
open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalTwoDonorInterval (Affordable)
open OriginalParentReturnWords (Meet)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route odds itinerary)
open OneFamilyChainEndToEnd (V)
open private route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private upper_phase from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private slope_price from Collatz.Community.Ledger.OriginalBoundedInverseWords
local notation "T" => shortcutStep

structure Certificate (B Y : ℕ) : Prop where
  donors : ∃ c e, 0<c ∧ c%9=1 ∧ 0<e ∧ e%9=1 ∧
    Route lowerWord c Y ∧ Route upperWord e (upper Y) ∧
    196609*c≤Y ∧ 196609*e≤Y ∧ Y<T^[58] c
  lower_affordable : Affordable B B
  upper_affordable : Affordable B (upper B)
  tree : ∃ A, Path [(16,9)] Y A ∧ ∀ {xs c}, Path xs Y c ↔
    (xs=[] ∧ c=Y) ∨ (xs=[(16,9)] ∧ c=A)
  floor : ∀ {xs c}, Path xs Y c → 3*Y < 4*c

/-- The paper's actual original wallet misses every decreasing path
whenever its size obeys the indicated comparison with the terminal. -/
theorem Certificate.misses {B Y xs c} (cert : Certificate B Y)
    (wallet : 4*B ≤ (3*196609)*Y) (path : Path xs Y c) : B < 196609*c := by
  have floor := cert.floor path
  omega

theorem Certificate.ordinary {B Y : ℕ} (cert : Certificate B Y) (sparse : S B)
    (earlier : ∀ a, 0<a → a%9=1 → V a<V B → Meet a (upper a)) :
    Meet B (upper B) :=
  (OriginalTwoDonorInterval.ordinary sparse cert.lower_affordable cert.upper_affordable earlier).2.2

private theorem raised {Y c : ℕ} (yp : 1<Y) (path : Route lowerWord c Y) : Y < T^[58] c := by
  obtain ⟨z,pre,post⟩ := (route_append (lowerWord.take 58) (lowerWord.drop 58) c Y).mp
    (by simpa only [List.take_append_drop] using path)
  have atZ := (itinerary pre).1
  have len : (lowerWord.take 58).length=58 := by decide +kernel
  rw [len] at atZ
  rw [show lowerWord.drop 58=word 1 1 by decide +kernel] at post
  obtain ⟨v,_,left,right⟩ := block_iff.mp post
  simp only [pow_one] at left right
  omega

private theorem transport_floor {Y u c : ℕ} (yp : 0<Y) (small : 3*b<4*u)
    (ratio : Y*u≤b*c) : 3*Y<4*c := by
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  calc
    _ = (3*b)*Y := by ring
    _ < (4*u)*Y := Nat.mul_lt_mul_of_pos_right small yp
    _ = 4*(Y*u) := by ring
    _ ≤ 4*(b*c) := Nat.mul_le_mul_left _ ratio
    _ = _ := by ring

private theorem word_precision {H Y} (state : State b H b Y) :
    Y ≡ b [MOD 3^(max (odds lowerWord) (odds upperWord)+2)] := by
  apply state.near.of_dvd
  apply pow_dvd_pow
  rw [lower_word.2.1,upper_word.2.1]
  have room : 94≤b*b := by decide +kernel
  omega

private theorem lower_rate : 196609*2^lowerWord.length ≤ 3^odds lowerWord := by
  rw [lower_word.1,lower_word.2.1]
  exact rates.1.le

private theorem upper_rate : (9*196609)*2^upperWord.length ≤ 3^odds upperWord := by
  rw [upper_word.1,upper_word.2.1]
  calc
    (9*196609)*2^128 = 196609*(9*2^128) := by ring
    _ ≤ _ := rates.2.le

/-- The generic funded-word induction bridge applies to the same two routes. -/
theorem callback {d k r w B C₀ Z Y H : ℕ} (start : ExactChain d k w B C₀ Z)
    (term : TerminalRun r Z Y) (state : State b H b Y) :
    ∀ P : ℕ→Prop, Invariant P → TriplingAgreementBelowWith V P B → Q P B :=
  (OriginalFundedWordTransfer.pair start term positive state.scope lower_price.1 upper_price.1
    lower_word.2.2 upper_word.2.2 lower_rate upper_rate (word_precision state)).2.2.2

/-- Earlier run lengths and clock separation may be prescribed.
For every resulting parent, both original components have affordable
ordinary sources, and the classification covers all decreasing paths. -/
theorem cofinal (d k r N L h₀ : ℕ) (deep : 244 ≤ d) :
    ∃ H≥h₀, ∃ w B C₀ Z Y, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C₀ ∧
      ExactChain d k w B C₀ Z ∧ Apart B N ∧ TerminalRun r Z Y ∧
      State b H b Y ∧ Certificate B Y := by
  obtain ⟨H,depth,w,B,C₀,Z,Y,far,big,smaller,sB,sC,start,apart,term,state,paired⟩ :=
    OriginalDecreasingBlockTree.cofinal d k r b N L h₀ deep positive grade_two
  have near := word_precision state
  have yp : 1<Y := (by decide +kernel : 1<b).trans_le state.scope
  have nearL := near.of_dvd (pow_dvd_pow 3
    (Nat.add_le_add_right (le_max_left (odds lowerWord) (odds upperWord)) 2))
  have nearU := (upper_phase positive state.scope near).of_dvd (pow_dvd_pow 3
    (Nat.add_le_add_right (le_max_right (odds lowerWord) (odds upperWord)) 2))
  obtain ⟨c,cp,lo,lc⟩ := OriginalFundedWordTransfer.push positive (by omega) lower_price.1
    lower_word.2.2 nearL
  obtain ⟨e,ep,hi,uc⟩ := OriginalFundedWordTransfer.push
    (by decide +kernel : 0<upper b) (by unfold upper; omega : 0<upper Y) upper_price.1
    upper_word.2.2 nearU
  have lp : 196609*c≤Y := by simpa using slope_price (F:=1) lo (by simpa using lower_rate)
  have ePay : (9*196609)*e≤upper Y := by simpa using slope_price (F:=1) hi (by simpa using upper_rate)
  have up : 196609*e≤Y := by unfold upper at ePay; omega
  have altL : Affordable B Y := ⟨c,cp,lp.trans smaller.le,lowerWord.length,0,(itinerary lo).1⟩
  have altU : Affordable B (upper Y) := ⟨e,ep,up.trans smaller.le,upperWord.length,0,(itinerary hi).1⟩
  obtain ⟨fundL,fundU⟩ := OriginalTwoDonorInterval.transport_pair (term.original start).1 altL altU
  have lowerAd : c%9=1 := (show c%9=C%9 from lc).trans lower_price.2.1
  have upperAd : e%9=1 := (show e%9=U%9 from uc).trans upper_price.2.1
  have original : Path [(16,9)] b leaf := path_iff.mpr (.inr ⟨rfl,rfl⟩)
  obtain ⟨A,edge,_⟩ := (paired [(16,9)]).2 original
  refine ⟨H,depth,w,B,C₀,Z,Y,far,big,smaller,sB,sC,start,apart,term,state,
    ⟨⟨c,e,cp,lowerAd,ep,upperAd,lo,hi,lp,up,raised yp lo⟩,fundL,fundU,⟨A,edge,?_⟩,?_⟩⟩
  · intro xs z
    constructor
    · intro path
      obtain ⟨u,shadow,_⟩ := (paired xs).1 path
      rcases path_iff.mp shadow with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact .inl ⟨rfl,Walk.unique path (.nil Y)⟩
      · exact .inr ⟨rfl,Walk.unique path edge⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact .nil _
      · exact edge
  · intro xs z path
    obtain ⟨u,shadow,_⟩ := (paired xs).1 path
    exact transport_floor (by omega) (tree_floor shadow)
      (OriginalDecreasingBlockTree.Path.ratio shadow path state.scope)

/-- With no optional earlier repetitions, the two words fund the
original parent and no positive decreasing block path of any length
reaches its actual wallet. -/
theorem baseline (d N L h₀ : ℕ) (deep : 244 ≤ d) :
    ∃ H≥h₀, ∃ w B C₀ Z Y, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C₀ ∧
      ExactChain d 0 w B C₀ Z ∧ Apart B N ∧ TerminalRun 0 Z Y ∧
      State b H b Y ∧ B≤2*Y ∧ Certificate B Y ∧
      ∀ {xs c}, Path xs Y c → B<196609*c := by
  obtain ⟨H,depth,w,B,C₀,Z,Y,far,big,less,sB,sC,start,apart,term,state,cert⟩ :=
    cofinal d 0 0 N L h₀ deep
  have cap := OriginalPositiveCenterAdvancedDonorBarrier.original_size start term
  exact ⟨H,depth,w,B,C₀,Z,Y,far,big,less,sB,sC,start,apart,term,state,cap,cert,
    fun path => cert.misses (by omega) path⟩

#print axioms Certificate.misses
#print axioms cofinal
#print axioms baseline
#print axioms callback
end CollatzConjecture.OriginalNonmonotoneDonorRealization
