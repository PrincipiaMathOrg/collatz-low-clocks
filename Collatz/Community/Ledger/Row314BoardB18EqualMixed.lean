import Collatz.Community.Ledger.Row314BoardB18Mark
import Collatz.Community.Ledger.Row314BoardB18EqualPhysical
import Collatz.Community.Ledger.Row314WeightedPhysicalInventory

namespace CollatzConjecture.Row314BoardB18EqualMixed

open Row314CommonRank (Guard parent)
open Row314NestedSiblingRule (Base Mark)
open Row314BoardB18Mark (buyer)
open Row314BoardB18IssuerKeep (Hull)
open Row314BoardB18EqualPhysical (upper2143 lower2526 upper2526)
open Row314WeightedPhysicalInventory (Port Pair)
open Row314WeightedRepresentatives (EarlierSparse)
open private rooted from Collatz.Community.Ledger.Row314WeightedPhysicalInventory
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- The original two physical issuer charts pay both contacts at the same buyer.
Increasing the positive integral Three exchange factor preserves these prices. -/
theorem pair_of_hull {M b source : ℕ} (pos : 0 < M) (hull : Hull source b) :
    Pair M b source := by
  have cash : b ≤ M*b := Nat.le_mul_of_pos_left b pos
  rcases hull with ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · constructor
    · exact ⟨541234+1119744*t,0,0,by omega,le_trans (by omega) cash,rfl⟩
    · refine ⟨684999+1417176*t,1,7,by omega,le_trans (by omega) cash,?_⟩
      simpa only [Function.iterate_one] using (upper2143 t).symm
  · constructor
    · exact ⟨8099059+13436928*t,0,3,by omega,le_trans (by omega) cash,(lower2526 t).symm⟩
    · exact ⟨5765834+9565938*t,0,13,by omega,le_trans (by omega) cash,(upper2526 t).symm⟩

/-- The issuer guard, residual, terminal and paid physical comparison are at the
same actual witness of the original B18 Mark. -/
theorem inventory {M : ℕ} (pos : 0 < M) (j : ℕ) (mark : Mark Extra (buyer j)) :
    ∃ h, Guard h ∧ Base Extra h ∧ h%8=7 ∧
      Row314CostedPointed.terminal h (buyer j) ∧ Pair M (buyer j) (parent h) := by
  obtain ⟨h,gd,res,phase,term,hull⟩ := Row314BoardB18Mark.required j Extra mark
  exact ⟨h,gd,res,phase,term,pair_of_hull pos hull⟩

theorem excluded {M : ℕ} (pos : 0 < M) (j : ℕ) (mark : Mark Extra (buyer j))
    (earlier : EarlierSparse M (buyer j)) : False := by
  obtain ⟨h,gd,res,phase,_,lo,hi⟩ := inventory pos j mark
  exact Row314RelayCrown.block gd res phase (rooted earlier lo) (rooted earlier hi)

theorem excluded_at {M u : ℕ} (pos : 0 < M) (row : u%262144=224419)
    (mark : Mark Extra (parent (2*u))) (earlier : EarlierSparse M (parent (2*u))) : False := by
  have addr : parent (2*u) = buyer (u/262144) := by
    have div := Nat.mod_add_div u 262144
    unfold parent buyer
    omega
  rw [addr] at mark earlier
  exact excluded pos _ mark earlier

#print axioms pair_of_hull
#print axioms excluded_at
end CollatzConjecture.Row314BoardB18EqualMixed
