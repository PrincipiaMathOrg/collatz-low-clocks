import Collatz.Community.Ledger.TriplingDelayedVisitorCofinal
import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual

/-! A five-step recovered parent with a genuine 47-step short ancestor
(Principia part lean-8da5cb7c4bf7; parent, ancestor and analysis by @uimspeedrun).

At k = 2j, j = 2796575624312055851551790338573984072817160247587306001820790424336271712889,
B = 10+144k = 805413779801872085246915617509307412971342151305144128524387642208846253312042:
* `TriplingMersenneSupport.S B` (row-zero source 4B-1 survives its full size clock);
* `TwentyOneVisitor.Remaining k`: the upper forward test at 9B-1 fails through B.log2+1,
  and `wordTest (6B-1)` fails for every D ≤ (6B).log2 (v3(16(6B-1)+1) = 42 < 43);
  the two even-index exclusions come from `TriplingDelayedVisitorCofinal`;
* `DelayedTwentyOneVisitor.Paid k` with r = 55;
* `TriplingShortAncestorResidual.extended k = true`: forwardCheck B B pays (clock 62) and
  y = 2^42((16(6B-1)+1)/3^42)-1 satisfies 196609y ≤ B and T^47 y = 9B-1, 47 ≤ B.log2+1.
This is one parent only; no share of S is claimed. -/
namespace CollatzConjecture.FiveStepShortAncestorOverlap
open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private excludes_even from Collatz.Community.Ledger.TriplingDelayedVisitorCofinal

def j₀ : ℕ := 2796575624312055851551790338573984072817160247587306001820790424336271712889
def k₀ : ℕ := 2*j₀
def B₀ : ℕ := 805413779801872085246915617509307412971342151305144128524387642208846253312042
def y₀ : ℕ := 3107831100135113180138837247054487360077134924950134715635836994193457151

theorem B₀_eq : 10+144*k₀ = B₀ := by decide +kernel

set_option maxHeartbeats 0 in
theorem sparse_k₀ : TriplingMersenneSupport.S (10+144*k₀) := by
  rw [B₀_eq, show B₀ = 154+144*5593151248624111703103580677147968145634320495174612003641580848672543425777
    by decide +kernel]
  let ray : RequestRay := ⟨615,576,154,144⟩
  have reg : TriplingMersenneSupport.paperRequests[0]?=some ray := rfl
  change sparse Nat.size TriplingMersenneSupport.paperRequests (parent ray _)=true
  apply sparse_of_request (List.mem_of_getElem? reg) (by decide) (by decide +kernel)
  have sz : (source ray 5593151248624111703103580677147968145634320495174612003641580848672543425777).size
      = 261 := by
    apply le_antisymm
    · exact Nat.size_le.mpr (by decide +kernel)
    · exact Nat.lt_size.mpr (by decide +kernel)
  rw [sz]
  decide +kernel

set_option maxHeartbeats 0 in
theorem upper_forward_miss : ¬ forwardTest B₀ (9*B₀-1) := by
  intro f
  have h : ResistantTwoBlockNative.forwardCheck B₀ (9*B₀-1) = false := by decide +kernel
  rw [(ResistantTwoBlockNative.forwardCheck_true _ _).mpr f] at h
  exact absurd h (by decide)

set_option maxHeartbeats 0 in
theorem upper_word_miss : ¬ wordTest (6*B₀-1) := by
  rintro ⟨D,hD,h⟩
  have all : (List.range ((6*B₀-1+1).log2+1)).all
      (fun D => !decide (3^(2*D+35) ∣ 2^D*(6*B₀-1)+1)) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.not_eq_eq_eq_not,Bool.not_true,
    decide_eq_false_iff_not] at all
  exact all D (by omega) h

theorem not_good : ¬ good k₀ := by
  intro g
  change (_ ∨ _) ∧ (forwardTest (10+144*k₀) (9*(10+144*k₀)-1) ∨
    wordTest (6*(10+144*k₀)-1)) at g
  rw [B₀_eq] at g
  rcases g.2 with f | w
  · exact upper_forward_miss f
  · exact upper_word_miss w

theorem remaining_k₀ : TwentyOneVisitor.Remaining k₀ := by
  have ex := excludes_even j₀
  exact ⟨⟨not_good,ex.2⟩,ex.1⟩

theorem paid_k₀ : DelayedTwentyOneVisitor.Paid k₀ :=
  ⟨j₀,55,80946053643822170871078050872551943107798806691015337745,
    696217829558295538035096412272208044109505122175259,
    174646273962190281159077239242257255753504612191024894632306,
    rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxHeartbeats 0 in
theorem lower_forward_pays : ResistantTwoBlockNative.forwardCheck B₀ B₀ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem short_ancestor_47 :
    0 < y₀ ∧ 196609*y₀ ≤ B₀ ∧ 47 ≤ B₀.log2+1 ∧ shortcutStep^[47] y₀ = 9*B₀-1 := by
  decide +kernel

theorem extended_k₀ : TriplingShortAncestorResidual.extended k₀ = true := by
  have sa : TriplingShortAncestorResidual.shortAncestor B₀ (9*B₀-1) = true :=
    (TriplingShortAncestorResidual.shortAncestor_iff ..).mpr
      ⟨y₀,47,short_ancestor_47.1,short_ancestor_47.2.1,short_ancestor_47.2.2.1,
        short_ancestor_47.2.2.2⟩
  unfold TriplingShortAncestorResidual.extended
  simp only [B₀_eq, lower_forward_pays, sa, Bool.true_and, Bool.or_true]

/-- Some original sparse parent lies in the twenty-one-visitor residual, is paid by the
five-step delayed visitor, and is also recognized by the short-ancestor recognizer. -/
theorem exists_overlap : ∃ k, TriplingMersenneSupport.S (10+144*k) ∧
    TwentyOneVisitor.Remaining k ∧ DelayedTwentyOneVisitor.Paid k ∧
    TriplingShortAncestorResidual.extended k = true :=
  ⟨k₀,sparse_k₀,remaining_k₀,paid_k₀,extended_k₀⟩

#print axioms exists_overlap

end CollatzConjecture.FiveStepShortAncestorOverlap
