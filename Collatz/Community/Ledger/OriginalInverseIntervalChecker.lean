import Collatz.Community.Ledger.OriginalInverseCandidateIntervals

/-! An executable scan of the short candidate intervals for the original
inverse search. The old search specification gives its exact semantics. -/
namespace CollatzConjecture.OriginalInverseIntervalChecker

open Function
open OriginalInverseCandidateIntervals (Candidate search_iff_intervals)
open TriplingShortAncestorResidual (search)

private def slopeAllowed (B Z j a : ℕ) : Bool := decide
  (2*196609*(2^j*Z) < 3*(3^a*B) ∧ 3^a*B < 2*196609*(2^j*Z))

/-- At every clock, the slope gate admits at most one odd count. Each
admitted count has at most `j+1` candidate starts. -/
def check (B n Z : ℕ) : Bool := (List.range n).any fun i =>
  let j := i+1
  (List.range (j+1)).any fun a =>
    slopeAllowed B Z j a &&
      (List.range (j+1)).any fun k =>
        let q := (2^j*Z)/3^a
        let y := q-j+k
        decide (0 < y ∧ 196609*y ≤ B ∧ y ≤ q ∧ shortcutStep^[j] y=Z)

theorem check_eq_search {B n Z : ℕ} (large : 2*196609*n < B) (base : B ≤ Z) :
    check B n Z = search B n Z := by
  apply Bool.eq_iff_iff.mpr
  rw [search_iff_intervals large base]
  simp only [check,slopeAllowed,List.any_eq_true,List.mem_range,Bool.and_eq_true_iff,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,a,ha,⟨slope_low,slope_high⟩,k,_,yp,fee,high,route⟩
    refine ⟨i+1,by omega,by omega,a,_,?_,route⟩
    exact ⟨by omega,yp,fee,Nat.le_add_right _ _,high,slope_low,slope_high⟩
  · rintro ⟨j,cap,positive,a,y,candidate,route⟩
    obtain ⟨a_cap,yp,fee,low,high,slope_low,slope_high⟩ := candidate
    let q := (2^j*Z)/3^a
    let k := y-(q-j)
    have same : q-j+k=y := by dsimp [k]; change q-j ≤ y at low; omega
    have small : k < j+1 := by dsimp [k]; change y ≤ q at high; omega
    refine ⟨j-1,by omega,?_⟩
    rw [show j-1+1=j by omega]
    refine ⟨a,by omega,⟨slope_low,slope_high⟩,k,small,?_⟩
    change 0 < q-j+k ∧ 196609*(q-j+k) ≤ B ∧ q-j+k ≤ q ∧ shortcutStep^[j] (q-j+k)=Z
    rw [same]
    exact ⟨yp,fee,high,route⟩

#print axioms check_eq_search
end CollatzConjecture.OriginalInverseIntervalChecker
