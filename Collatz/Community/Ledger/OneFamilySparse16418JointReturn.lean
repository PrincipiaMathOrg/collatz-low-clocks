import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseSourcePrice

import Collatz.Community.Ledger.TriplingBinarySurvivalRays

namespace CollatzConjecture.OneFamilySparse16418JointReturn
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseSourceTransport
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

open TriplingPaperOccupancyCensus
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
private def block101 := numericGroup06[5]'(by decide)
private theorem member101 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader block101.count block101.start block101.bits)[i]? = some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block101, List.mem_flatten.mpr ⟨numericGroup06, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 6)
      (show verifiedPackedGroups[6]? = some numericGroup06 from rfl)
  · exact List.getElem_mem (n := 5) (by decide : 5 < numericGroup06.length)
  · exact List.mem_of_getElem? found

private def request : RequestRay := ⟨829119,497664,251561098,150994944⟩
private theorem registered : request ∈ paperRequests := member101 _ 15 (by decide +kernel)

def buyer (k : ℕ) := 416832899399571610+493024690386763776*k
def donor (k : ℕ) := 148374601397601418+175495605123022848*k
def owner (k : ℕ) := 489027616911039+578415690713088*k
/-- A cheaper original row-6481 filing supplies both physical comparisons. -/
theorem original (k : ℕ) (held : drops (owner k) (Nat.size (owner k)) (owner k) = false)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer k)) : Q P (buyer k) := by
  have issued : S (donor k) := by
    have eqn : parent request (982646155+1162261467*k)=donor k := by
      dsimp [request,parent,donor]; omega
    rw [←eqn]
    apply sparse_of_request registered (by decide) (by dsimp [request,parent]; omega)
    have who : source request (982646155+1162261467*k)=owner k := by
      dsimp [source,request,owner]; omega
    simpa only [who] using held
  have smaller := OneFamilySparseSourcePrice.comparison (show 0<donor k by unfold donor; omega)
    (show donor k%9=1 by unfold donor; omega) (show donor k<buyer k by unfold donor buyer; omega)
    (fun _ => issued) below
  change P (donor k) ↔ P (9*(donor k)-1) at smaller
  change P (buyer k) ↔ P (9*(buyer k)-1)
  unfold buyer donor at *
  have low := (row 416832899399571610 493024690386763776 22 5868331402932479 6940988288557056 k (by decide +kernel) (by decide +kernel)).trans
    (row 148374601397601418 175495605123022848 11 5868331402932479 6940988288557056 k (by decide +kernel) (by decide +kernel)).symm
  have high := (row 3751496094596144489 4437222213480873984 22 475334843637530717 562220051373121536 k (by decide +kernel) (by decide +kernel)).trans
    (row 1335371412578412761 1579460446107205632 11 475334843637530717 562220051373121536 k (by decide +kernel) (by decide +kernel)).symm
  rw [show 9*(148374601397601418+175495605123022848*k)-1=1335371412578412761+1579460446107205632*k by omega] at smaller
  rw [show 9*(416832899399571610+493024690386763776*k)-1=3751496094596144489+4437222213480873984*k by omega]
  exact (move inv low).trans (smaller.trans (move inv high).symm)

private theorem keep (n f x : ℕ) (bound : ∀ j ≤ f, n ≤ shortcutStep^[j] x) :
    drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have head := bound 0 (by omega)
    change n ≤ x at head
    simp [drops, Nat.not_lt_of_ge head]
  | succ f ih =>
    have head := bound 0 (by omega)
    change n ≤ x at head
    rw [drops, show decide (0<x ∧ x<n)=false by simp [Nat.not_lt_of_ge head], Bool.false_or]
    apply ih
    intro j hj
    exact bound (j+1) (by omega)

private theorem prefix_safe (j i : ℕ) (hi : i ≤ 11) : owner j ≤ shortcutStep^[i] (owner j) := by
  unfold owner
  interval_cases i
  · exact le_rfl
  · rw [row 489027616911039 578415690713088 1 733541425366559 867623536069632 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 2 1100312138049839 1301435304104448 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 3 1650468207074759 1952152956156672 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 4 2475702310612139 2928229434235008 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 5 3713553465918209 4392344151352512 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 6 5570330198877314 6588516227028768 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 7 2785165099438657 3294258113514384 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 8 4177747649157986 4941387170271576 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 9 2088873824578993 2470693585135788 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 10 3133310736868490 3706040377703682 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 489027616911039 578415690713088 11 1566655368434245 1853020188851841 j (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))

/-- A genuine original purchase for every unit up to the stated growing bound. -/
theorem original_exponents (j e g M : ℕ) (pos : 0 < M) (sizeUnit : M ≤ 2^e)
    (phase : 1566655368434246+1853020188851841*j = 2^(2*e+g)*M)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  let H := 2*e+g
  have phase' : 1566655368434246+1853020188851841*j = 2^H*M := phase
  have small : 2*(owner j) < 2^H*M := by rw [←phase']; unfold owner; omega
  have crest : shortcutStep^[11] (owner j) = 2^H*M-1 := by
    unfold owner
    rw [row 489027616911039 578415690713088 11 1566655368434245 1853020188851841 j (by decide +kernel) (by decide +kernel), ←phase']
    omega
  have bits : owner j < 2^(H+(e+1)) := by
    rw [pow_add]
    have cap : M ≤ 2^(e+1) := sizeUnit.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (show owner j < 2^H*M by omega).trans_le (Nat.mul_le_mul_left _ cap)
  have gain : 2^e*2^H ≤ 3^H := by
    dsimp only [H]
    rw [pow_add, pow_add, pow_mul, pow_mul]
    calc 2^e*((2^2)^e*2^g) = 8^e*2^g := by
           rw [←Nat.mul_assoc, ←Nat.mul_pow]; rfl
         _ ≤ (3^2)^e*3^g := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) e)
              (Nat.pow_le_pow_left (by decide) g)
  have buffer : 2^(e+1)*owner j ≤ 3^H*M-1 := by
    have strict : 2^(e+1)*owner j < 3^H*M := calc
      2^(e+1)*owner j = 2^e*(2*owner j) := by rw [pow_succ]; ring
      _ < 2^e*(2^H*M) := Nat.mul_lt_mul_of_pos_left small (by positivity)
      _ = (2^e*2^H)*M := (Nat.mul_assoc _ _ _).symm
      _ ≤ 3^H*M := Nat.mul_le_mul_right M gain
    omega
  have safe := TriplingBinarySurvivalRays.survives_crest pos (prefix_safe j) crest bits buffer
  exact original j (keep _ _ _ safe) inv below

theorem originalH45 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 33970081945067632086864045299866) : Q P 33970081945067632086864045299866 :=
  original 68901380818106 (by decide +kernel) inv below
#print axioms originalH45

theorem originalH48 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 51316846100616721954209717049498) : Q P 51316846100616721954209717049498 :=
  original 104085752906938 (by decide +kernel) inv below
#print axioms originalH48

theorem originalH51 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P 1022735638811365754525567335028890) : Q P 1022735638811365754525567335028890 :=
  original 2074410589881530 (by decide +kernel) inv below
#print axioms originalH51

#print axioms original
#print axioms original_exponents
end CollatzConjecture.OneFamilySparse16418JointReturn
