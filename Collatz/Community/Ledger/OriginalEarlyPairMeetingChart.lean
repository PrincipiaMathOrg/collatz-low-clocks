import Collatz.Community.Ledger.OriginalPrescribedMeetingClock
import Collatz.Community.Ledger.OriginalRelativeMeetingWindow

/-! # An earlier sparse comparison before two prescribed literal meetings

The 328-step affine child transfers its two arms to different arms of the
parent at parent clocks zero and four. Choosing the dyadic word on that
parent prescribes the two first meetings at clocks `r` and `r+328`.
A common long odd continuation of the row-zero sources makes both labels
sparse. This word is used by the ensuing original-rank construction.
-/
namespace CollatzConjecture.OriginalEarlyPairMeetingWord

open Function Filter FullHorizonOccupancy
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSeparatedCycleBlocks (Parameters)
open OriginalTransientUpperCycleTerminal (data certified)
open OriginalRelativeMeetingWindow (Prefix)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
open private inverse_class move from Collatz.Community.Ledger.OriginalPrescribedMeetingClock
open private dyadic_ten raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1500

/-- The minimum sum of independent clocks is `2*s`, uniquely at `(s,s)`. -/
def Optimal (Z s : ℕ) : Prop :=
  ∀ i j, i+j ≤ 2*s → (T^[i] Z=T^[j] (upper Z) ↔ i=s ∧ j=s)

structure Descent (r B C : ℕ) : Prop where
  parent_sparse : S B
  child_sparse : S C
  parent_profile : B%144=10
  child_profile : C%144=10
  smaller : C<B
  earlier : V C<V B
  balance : OriginalTransientUpperCycleChart.Edge B C
  lower : T^[328] C=B
  upper_return : T^[332] (upper C)=T^[4] (upper B)
  parent_minimum : Optimal B r
  child_minimum : Optimal C (r+328)

theorem Descent.coupled {r B C : ℕ} (h : Descent r B C) : OriginalSinglePairReduction.Coupled B C :=
  .inl ⟨⟨0,328,h.lower.symm⟩,⟨4,332,h.upper_return.symm⟩⟩

/-- The original rank at the smaller sparse parent supplies its own comparison. -/
theorem Descent.callback {r B C : ℕ} (h : Descent r B C) {P : ℕ→Prop}
    (inv : OriginalSinglePairReduction.Invariant P) (below : TriplingAgreementBelowWith V P B) :
    OriginalSinglePairReduction.Q P B := by
  have profile:=h.child_profile
  apply (h.coupled.agreement inv).mpr
  exact below C (by omega) (by omega) h.earlier

theorem word_pair {r : ℕ} (room : 5 ≤ r) (given : OriginalPrescribedMeetingClock.Cylinder r) :
    ∃ c>0, c<2^(328+r) ∧ ∀ {C : ℕ}, C≡c [MOD 2^(328+r)] →
      ∃ B, data.Edge B C ∧ data.Near 4 B ∧ B%16=10 ∧ C%16=10 ∧
        Prefix r B ∧ Prefix (328+r) C := by
  obtain ⟨b,_,_,b16,word⟩:=given
  obtain ⟨c,small,choose⟩:=inverse_class data r b
  have pair {C : ℕ} (near : C ≡ c [MOD 2^(328+r)]) :
      ∃ B, data.Edge B C ∧ data.Near 4 B ∧ B%16=10 ∧ C%16=10 ∧
        Prefix r B ∧ Prefix (328+r) C := by
    obtain ⟨B,edge,parent⟩:=choose near
    have ph : B%16=10 := (parent.of_dvd (pow_dvd_pow 2 (by clear * - room; omega : 4 ≤ r))).trans (show b ≡ 10 [MOD 2^4] from b16)
    have nearB : data.Near 4 B := Nat.modEq_zero_iff_dvd.mp
      (((show B ≡ 10 [MOD 2^4] from ph).mul_left data.den).add_right data.intercept |>.trans
        (Nat.modEq_zero_iff_dvd.mpr certified.binary_ten))
    have deep : data.Near (328+4) C := OriginalTransientUpperCycleChart.Edge.deeper edge nearB
    have phC:=dyadic_ten certified ((pow_dvd_pow 2 (by decide : 4 ≤ 328+4)).trans deep)
    have le : C ≤ B := by
      have h:=(Nat.mul_le_mul_right C certified.expands.le).trans ((Nat.le_add_right ..).trans_eq edge)
      exact Nat.le_of_mul_le_mul_left h (by positivity)
    have old:=word parent
    have lift (s : ℕ) (early : 4 ≤ s) : T^[328+s] C=T^[s] B ∧ T^[328+s] (upper C)=T^[s] (upper B) :=
      ⟨move (a:=id) (certified.lower edge nearB) (by clear * - early; omega),move (certified.upper_return edge nearB) early⟩
    refine ⟨B,edge,nearB,ph,phC,⟨old.head,old.meeting,old.apart⟩,?_,?_,?_⟩
    · intro i hi
      by_cases first : i ≤ 328+4+2
      · exact certified.raw_prefix deep i first
      · have raw:=raw_return certified edge nearB 4 le_rfl
        rw [show i=(i-(328+4+2))+(328+4+2) by clear * - first;omega,iterate_add_apply,raw,←iterate_add_apply]
        exact (show rowSource C ≤ rowSource B by clear * - le;unfold rowSource;omega).trans (old.head _ (by clear * - hi first;omega))
    · obtain ⟨lo,up⟩:=lift r (by clear * - room;omega)
      exact lo.trans (old.meeting.trans up.symm)
    · rw [show 328+r-1=328+(r-1) by clear * - room;omega,(lift (r-1) (by clear * - room;omega)).1,(lift (r-1) (by clear * - room;omega)).2]
      exact old.apart
  obtain ⟨_,_,_,_,pos,_⟩:=pair (C:=c) .rfl
  exact ⟨c,by clear * - pos;omega,small,fun atC=>pair atC⟩

theorem survives {Z r m e : ℕ} (pos : 0<Z) (head : Prefix r Z)
    (size : rowSource Z<2^(1251*m+4))
    (tail : 2^e∣T^[r+2] (rowSource Z)+1)
    (budget : 1251*m+4 ≤ r+2+e+300*m) (grows : 2*(300*m) ≤ e) : RowLive Z := by
  have raw : 0<rowSource Z := by unfold rowSource;omega
  have maxBits:=(Nat.log2_lt raw.ne').mpr size
  have live : Live (rowSource Z) := ⟨raw,full_horizon_of_odd_tail (C:=300*m) raw head.head tail (by clear * - budget maxBits;omega) (gain grows)⟩
  have old:=(live_iff_drops raw).mp live
  rwa [←size_pos raw] at old


#print axioms word_pair
#print axioms survives
#print axioms Descent.callback
end CollatzConjecture.OriginalEarlyPairMeetingWord
