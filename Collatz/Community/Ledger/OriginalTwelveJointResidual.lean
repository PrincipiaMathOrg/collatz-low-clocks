import Collatz.Community.Ledger.OriginalRowZeroTwelvePaired
import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockBarrier

/-! # One inverse-path exclusion controls both historical residuals

The historical bank consists of an initial odd block followed by halvings.
A paid hit at 6C−1 has a total clock strictly below 65/41 times its odd
count. Thus a full inverse exclusion through 2000m at the larger upper
arm also excludes the smaller parent's bank and inverse searches when
its upper arm returns within eleven steps and the larger parent has at
most 1260m bits.
-/
namespace CollatzConjecture.OriginalTwelveJointResidual

open Function
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalPositiveCenterTwoBlock (word word_counts)
open TriplingPhysicalBitHorizonWords (itinerary)
open private atPair from Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
local notation "T" => shortcutStep

def NoUpper (B L : ℕ) : Prop := ∀ {y j : ℕ}, 0<y → 196609*y≤B → j≤L → T^[j] y≠upper B

/-- The price of the bank's odd-block source bounds its total clock.
The odd count is bounded by the initial payer's binary length. -/
theorem bank_path {B C : ℕ} (low : 154≤C) (smaller : C≤B)
    (yes : TriplingExactWordDecision.bank C (6*C-1)=true) :
    ∃ y h j : ℕ, 0<y ∧ 196609*y≤C ∧ h≤B.log2 ∧ 41*j<65*h ∧ T^[j] y=6*C-1 := by
  simp only [TriplingExactWordDecision.bank,List.any_eq_true,List.mem_range] at yes
  obtain ⟨d,_,h,_,witness⟩:=yes
  let u:=(2^d*(6*C-1)+1)/3^h
  let y:=2^h*u-1
  have facts : 0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*(6*C-1)+1 ∧ 196609*y≤C := by
    simpa only [atPair,decide_eq_true_eq,y,u] using witness
  obtain ⟨up,yp,one,two,fee⟩:=facts
  have enough : 2^h≤B := (Nat.le_mul_of_pos_right _ up).trans (by omega)
  have clock := (Nat.le_log2 (by omega : B≠0)).mpr enough
  have gain : 2^(h+d)<3^h := by
    have scaled : 2^(h+d)*u<3^h*u := calc
      2^(h+d)*u = 2^d*(y+1) := by rw [one,pow_add];ring
      _ ≤ 2^d*(6*C-1) := Nat.mul_le_mul_left _ (by omega)
      _ < 3^h*u := by omega
    exact Nat.lt_of_mul_lt_mul_right scaled
  have cap : (3^h)^41≤((2:ℕ)^65)^h := by
    rw [←pow_mul,Nat.mul_comm h 41,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) h
  have exp := (Nat.pow_lt_pow_left gain (by decide : (41:ℕ)≠0)).trans_le cap
  rw [←pow_mul,←pow_mul] at exp
  have time := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp exp
  have route := OriginalPositiveCenterTwoBlockBarrier.block_iff.mpr ⟨u,up,one,two⟩
  have endpt:=(itinerary route).1
  rw [(word_counts h d).1] at endpt
  exact ⟨y,h,h+d,yp,fee,clock,by omega,endpt⟩

private theorem full_miss {C : ℕ} (low : 154≤C) (profile : C%144=10)
    (live : TriplingOneFamilySparseRequests.drops (rowSource C) (rowSource C).size (rowSource C)=false)
    (bank : TriplingExactWordDecision.bank C (6*C-1)=false)
    (no : NoUpper C (C.log2+1)) : Residual4 C := by
  have miss (j : ℕ) (time : j≤C.log2+1) : TriplingShortAncestorResidual.search C j (upper C)=false := by
    cases flag : TriplingShortAncestorResidual.search C j (upper C) with
    | false => rfl
    | true =>
      obtain ⟨y,i,yp,fee,scope,hit⟩ := (TriplingShortAncestorResidual.search_iff ..).mp flag
      exact (no yp fee (scope.trans time) hit).elim
  have inverse:=miss _ le_rfl
  have shallow:=miss (TriplingSymmetricResidual.clock C) (Nat.min_le_left ..)
  have short : TriplingShortAncestorResidual.shortAncestor C (upper C)=false := by
    rwa [←TriplingShortAncestorResidual.reverse_search_eq]
  have forward:=OriginalRowZeroInheritedCallback.forward_miss low profile live
  have row : 10+144*(C/144)=C := by omega
  change Residual4 C
  change TriplingFullHorizonResidual.test4 (C/144)=false
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  dsimp only
  change ResistantTwoBlockNative.forwardCheck C (9*C-1)=false at forward
  change TriplingShortAncestorResidual.shortAncestor C (9*C-1)=false at short
  change TriplingShortAncestorResidual.search C (TriplingSymmetricResidual.clock C) (9*C-1)=false at shallow
  change TriplingShortAncestorResidual.search C (C.log2+1) (9*C-1)=false at inverse
  simp only [row,forward,bank,shallow,inverse,short,Bool.and_false,Bool.or_false]

/-- The same longer exclusion at B controls the historical test of any
smaller live row-zero parent with a short ordinary upper-arm return. -/
theorem child {m B C D : ℕ} (scale : 10≤ m) (low : 154≤C) (smaller : C≤B)
    (profile : C%144=10)
    (live : TriplingOneFamilySparseRequests.drops (rowSource C) (rowSource C).size (rowSource C)=false)
    (cap : B.log2+1≤1260*m) (short : D≤11) (returns : T^[D] (upper C)=upper B)
    (no : NoUpper B (2000*m)) : Residual4 C := by
  have transport {y j : ℕ} (visit : T^[j] y=upper C) : T^[D+j] y=upper B := by
    rw [iterate_add_apply,visit,returns]
  apply full_miss low profile live
  · rw [Bool.eq_false_iff]
    intro yes
    obtain ⟨y,h,j,yp,fee,room,speed,hit⟩:=bank_path low smaller yes
    have next : T (6*C-1)=upper C := by
      unfold shortcutStep upper
      split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega
    have arrival : T^[j+1] y=upper C := by rw [iterate_succ_apply',hit,next]
    exact no yp (fee.trans smaller) (by omega) (transport arrival)
  · intro y j yp fee clock hit
    have order : C.log2≤B.log2 := (Nat.le_log2 (by omega : B≠0)).mpr
      (((Nat.le_log2 (by omega : C≠0)).mp (le_refl C.log2)).trans smaller)
    exact no yp (fee.trans smaller) (by omega) (transport hit)

/-- The literal original fourth residual holds on both sides of the
twelve-step reduction under the single extended parent exclusion. -/
theorem paired {m u : ℕ} (scale : 10≤ m) (step : OriginalRowZeroTwelveReturn.Step u)
    (cap : (OriginalRowZeroTwelveReturn.B u).log2+1≤1260*m)
    (no : NoUpper (OriginalRowZeroTwelveReturn.B u) (2000*m)) :
    Residual4 (OriginalRowZeroTwelveReturn.B u) ∧ Residual4 (OriginalRowZeroTwelveReturn.C u) := by
  obtain ⟨_,less,_,low,bp,cp⟩:=OriginalRowZeroTwelveReturn.bounds u
  exact ⟨child scale (low.trans less.le) le_rfl bp step.parent_live cap (D:=0) (by decide) rfl no,
    child scale low less.le cp step.child_live cap (by decide : 11≤11) step.upper_return no⟩

#print axioms bank_path
#print axioms child
#print axioms paired
end CollatzConjecture.OriginalTwelveJointResidual
