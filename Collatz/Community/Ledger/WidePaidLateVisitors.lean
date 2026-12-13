import Mathlib
import Collatz.Community.Ledger.WidePaidDiophantine
import Collatz.Community.Ledger.WidePaidLongCount
import Collatz.Community.Ledger.WidePaidPathGeometry
import Collatz.Community.Ledger.WidePaidRotation

/-! Actual parent indices admitted by the late-clock arithmetic envelope. -/
namespace CollatzConjecture.WidePaidLateVisitors
open Finset Function WidePaidProgression WidePaidEnumeration WidePaidResidues
open WidePaidPathGeometry WidePaidDiophantine WidePaidLongCount

def admissible (m j a : ℕ) : Prop :=
  100*m < j ∧ j ≤ 2000*m ∧ 2^j ≤ 3^a ∧ 3^a ≤ (20*196609)*2^j

noncomputable def visitors (m : ℕ) (i : ℕ × ℕ × ℕ) : Finset ℕ := by
  classical
  let k := prefixLength (1000*m)
  exact (range (count m)).filter fun t =>
    admissible m i.1 i.2.1 ∧ ∃ y : ℕ, y % 2^k ∈ eligible k ∧
      (2^i.1*(9*parent m (term m t)-1))/3^i.2.1 = y+i.2.2

/-- Parent indices meeting the inverse envelope on any late clock occupy at most one percent. -/
theorem envelope_count (cz : CZRational23) : ∃ m₀, ∀ m ≥ m₀,
    100 * ((triples (1000*m)).biUnion (visitors m)).card ≤ count m := by
  classical
  obtain ⟨m₀,grid⟩ := slope_approximant cz
  refine ⟨max 33 m₀, ?_⟩
  intro m hm
  have mh : 33 ≤ m := (Nat.le_max_left ..).trans hm
  apply late_union_bound mh (visitors m)
  intro i _
  rcases i with ⟨j,a,d⟩
  by_cases live : admissible m j a
  case pos =>
    right
    obtain ⟨late,clock,lo,hi⟩ := live
    let k := prefixLength (1000*m)
    have cap : 10*k ≤ 1000*m := prefix_fits (by omega)
    obtain ⟨p,q,big,top,cop,err⟩ := grid m ((Nat.le_max_right ..).trans hm) j a k late clock cap lo hi
    refine ⟨q,big.le,top,?_⟩
    have range_a := (slope_window (by omega : 1 ≤ m) late clock cap lo hi).1
    have slope := reduced_slope (by omega : 1 ≤ m) (by omega : k ≤ 1000*m+109+j) range_a
    rw [←slope] at err
    have qp : 1 ≤ q := by omega
    apply WidePaidRotation.count_floor_bins (x := intercept m j a) (d := (d:ℤ)) (by positivity) qp top cop err
    · exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    · intro t ht
      rcases mem_filter.mp ht with ⟨ti,_,y,residue,offset⟩
      exact ⟨mem_range.mp ti,y % 2^k,residue, floor_residue (by omega) offset⟩
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact live ((mem_filter.mp ht).2.1)

/-- Every surviving late last-affordable witness satisfying the ledger's endpoint envelope
is counted at its actual parent index. -/
theorem mem_of_envelope {m t y j : ℕ} (hm : 33 ≤ m) (ht : t < count m)
    (yp : 0 < y) (late : 100*m < j) :
    let B := parent m (term m t)
    196609*y ≤ B → 2*(B/196609)+1 ≤ 3*y → j ≤ B.log2+1 →
    (∀ i ≤ j, y ≤ shortcutStep^[i] y) →
    (∃ a ≤ j, 3^a*y ≤ 2^j*(9*B-1) ∧ 2^j*(9*B-1) ≤ 3^a*(y+j)) →
    t ∈ (triples (1000*m)).biUnion (visitors m) := by
  classical
  intro B paid band clock safe envelope
  obtain ⟨a,aj,lo,hi⟩ := envelope
  obtain ⟨wlo,_,phase⟩ := (member_iff (by omega : 4 ≤ m)).mpr ⟨t,ht,rfl⟩
  have wp : 0 < term m t := (by unfold firstBound; positivity : 0 < firstBound m).trans_le wlo
  have source := last_source_large (by omega : 1 ≤ m) wp phase band
  have limit := clock.trans (clock_bound (by omega : 4 ≤ m) ht)
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+11 ≤ 200*m by omega)
  rw [pow_add,show (2:ℕ)^11=2048 by decide] at exp
  have self : m < 2^m := Nat.lt_two_pow_self
  have jy : j ≤ y := by omega
  obtain ⟨strip_lo,strip_hi,d,dj,offset⟩ := strip_and_offset yp paid band jy lo hi
  have res := late_source_mem hm wp phase band late safe
  apply mem_biUnion.mpr
  refine ⟨(j,a,d), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (show j < 2*(1000*m)+1 by omega), mem_product.mpr ⟨mem_range.mpr (show a < 2*(1000*m)+1 by omega), mem_range.mpr (show d < 2*(1000*m)+1 by omega)⟩⟩
  exact mem_filter.mpr ⟨mem_range.mpr ht, ⟨late,show j ≤ 2000*m by omega,strip_lo,strip_hi⟩,y,res,offset⟩

#print axioms envelope_count
#print axioms mem_of_envelope

end CollatzConjecture.WidePaidLateVisitors
