import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
import Collatz.Community.Ledger.OriginalSignedWallInverseWords

/-! # A prescribed paid word can end at either inverse-word obstruction

A nonempty word in the four direct return families can be fixed in advance.
The original sparse ancestors and all word-edge rank payments are retained.
At the resulting arbitrarily large endpoint every smaller admitted child
needs many odd moves to reach either unadvanced arm.
-/
namespace CollatzConjecture.OriginalInverseWordEndpointBarrier

open OriginalSignedWallInverseWords (Rule Paid letter)
open OriginalSinglePairReduction (Coupled upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun grade)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalGradeTwoInverseBarrier (shallow previous_addresses_fail rank_requires_sparse)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open TriplingPhysicalBitHorizonWords (Route odds)
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier

/-- No letter from any of the four available direct-return families
can follow on these two neighborhoods, regardless of its parameter. -/
theorem no_next {b W : ℕ} (sector : b=1 ∨ b=19) (near : W ≡ b [MOD 243]) :
    ∀ (i : Rule) (D : ℕ), ¬(letter i).edge W D := by
  intro i D
  cases i with
  | elastic branch n =>
    intro e
    exact (previous_addresses_fail sector near).1 branch n e.address
  | nineteen h deep =>
    intro e
    have actual : OriginalSignedWallGradeTwoNineteen.Child h W D := e
    rcases sector with one|nineteen
    · have other:=OriginalGradeTwoNineteenLetter.source deep actual
      have onePhase : W ≡ b [MOD 27] := near.of_dvd (by decide : 27∣243)
      change W%27=b%27 at onePhase
      omega
    · have val:=shallow (Or.inr nineteen) near
      rw [ite_eq_right (by omega : b≠1)] at val
      have ht:=actual.valuations.1
      omega

/-- A final grade-two endpoint with no further letter from the prescribed
families and the odd-step obstruction for any alternative direct word. -/
structure Endpoint (N b W : ℕ) : Prop where
  near : W ≡ b [MOD 243]
  grade_two : grade W=2
  stopped : ∀ (i : Rule) (D : ℕ), ¬(letter i).edge W D
  price : ∀ {D t : ℕ} {path : List Bool}, 0<D → D%9=1 → (t=W ∨ t=upper W) →
    Route path D t → odds path≤N → W≤D ∧ (V D<V W → S D)

theorem Endpoint.odd_cost {N b W D t : ℕ} {path : List Bool} (endpt : Endpoint N b W)
    (positive : 0<D) (admitted : D%9=1) (smaller : D<W) (arm : t=W ∨ t=upper W)
    (route : Route path D t) : N<odds path := by
  by_contra! small
  exact (endpt.price positive admitted arm route small).1.not_gt smaller

/-- The two run lengths, given nonempty word, terminal obstruction sector,
odd budget, initial independent meeting delay and size cutoff can be chosen
simultaneously on actual original sparse parents. -/
theorem cofinal (head : Rule) (tail : List Rule) (d k r p b N delay L : ℕ)
    (deep : 244≤d) (digits : N+2≤p) (sector : b=1 ∨ b=19) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y W, L<B ∧ S B ∧ S C ∧ V C<V B ∧
      ExactChain d k w B C Z ∧ Apart B delay ∧ TerminalRun r Z Y ∧ L<W ∧
      W ≡ b [MOD 3^p] ∧ OriginalSignedWallInverseWords.Route (head::tail) Y W ∧
      Paid (head::tail) Y W ∧ Coupled B W ∧ Endpoint N b W := by
  have admit : b%9=1 := by rcases sector with rfl|rfl <;> decide
  obtain ⟨w,big,odd,B,C,Z,Y,W,large,first,apart,middle,largest,phase,route,paid,pair⟩:=
    OriginalSignedWallInverseWords.cofinal head tail d k r (max p 5) b delay (max L b) deep
      (by omega) admit
  have final := phase.of_dvd (pow_dvd_pow 3 (le_max_left p 5))
  have bound : b≤W := (le_max_right ..).trans largest.le
  have close : W ≡ b [MOD 3^5] := phase.of_dvd (pow_dvd_pow 3 (le_max_right p 5))
  have guard : Endpoint N b W := ⟨close,grade_of_class (s:=5) (by decide) (grade_centers sector) close,
    no_next sector close,fun pos ad arm path small=>rank_requires_sparse sector bound
      (final.of_dvd (pow_dvd_pow 3 digits)) pos ad arm path small⟩
  exact ⟨w,(le_max_left ..).trans_lt big,odd,B,C,Z,Y,W,(le_max_left ..).trans_lt large,
    first.first.parent_sparse,first.first.child_sparse,first.first.paid,first,apart,middle,
    (le_max_left ..).trans_lt largest,final,route,paid,pair,guard⟩

#print axioms no_next
#print axioms Endpoint.odd_cost
#print axioms cofinal
end CollatzConjecture.OriginalInverseWordEndpointBarrier
