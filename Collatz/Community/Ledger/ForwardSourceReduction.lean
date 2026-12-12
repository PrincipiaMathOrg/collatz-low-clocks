import Collatz.Community.Ledger.SourcePriceReduction
import Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

/-! Whole request rays can be deleted when uniform forward iterates of
both physical arms are positive and strictly below their common source. -/

namespace CollatzConjecture.ForwardSourceReduction

open Function TriplingOneFamilySparseRequests
open SourcePriceReduction (RepresentedBelow)

/-- The two coefficients compared against the source are the value of the
    iterate at `a` and its change under translation by one stride `b`. -/
def clockFits (r : RequestRay) (a b j : ℕ) : Bool :=
  decide (2^j ∣ b ∧ 0 < shortcutStep^[j] a ∧ shortcutStep^[j] a < r.sourceBase ∧
    shortcutSlope j a * (b / 2^j) ≤ r.sourceStride)

def armFits (limit : ℕ) (r : RequestRay) (a b : ℕ) : Bool :=
  (List.range (limit+1)).any (clockFits r a b)

def forwardTest (limit : ℕ) (r : RequestRay) : Bool :=
  decide (0 < r.parentBase) &&
    armFits limit r r.parentBase r.parentStride &&
    armFits limit r (9*r.parentBase-1) (9*r.parentStride)

theorem iterate_on_ray {a b j : ℕ} (divides : 2^j ∣ b) (t : ℕ) :
    shortcutStep^[j] (a+b*t) =
      shortcutStep^[j] a + (shortcutSlope j a * (b / 2^j))*t := by
  have scale : 2^j * (b / 2^j) = b := Nat.mul_div_cancel' divides
  have start : a+b*t = a+2^j*((b / 2^j)*t) := by rw [← Nat.mul_assoc, scale]
  rw [start, shortcutIterate_add_pow, Nat.mul_assoc]

private theorem arm_sound {limit a b : ℕ} {r : RequestRay}
    (found : armFits limit r a b = true) (t : ℕ) :
    ∃ x, 0 < x ∧ x < source r t ∧ OneFamilyComponentMinimum.Joined (a+b*t) x := by
  obtain ⟨j, _, good⟩ := List.any_eq_true.mp found
  have data : 2^j ∣ b ∧ 0 < shortcutStep^[j] a ∧ shortcutStep^[j] a < r.sourceBase ∧
      shortcutSlope j a * (b / 2^j) ≤ r.sourceStride := of_decide_eq_true good
  obtain ⟨divides, positive, base, stride⟩ := data
  refine ⟨shortcutStep^[j] (a+b*t), ?_, ?_, ⟨j,0,rfl⟩⟩
  · rw [iterate_on_ray divides]
    exact lt_of_lt_of_le positive (Nat.le_add_right _ _)
  · rw [iterate_on_ray divides]
    exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t stride)

theorem forward_represented {limit : ℕ} {r : RequestRay}
    (test : forwardTest limit r = true) : RepresentedBelow r := by
  simp only [forwardTest, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨base, lo⟩, hi⟩ := test
  intro t
  obtain ⟨x, px, cx, jx⟩ := arm_sound lo t
  obtain ⟨y, py, cy, jy⟩ := arm_sound hi t
  have upper : 9 * parent r t - 1 = 9*r.parentBase-1 + (9*r.parentStride)*t := by
    unfold parent
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  exact ⟨x, y, px, cx, py, cy, jx, by rwa [upper]⟩

/-- Apply this filter to an already reduced table or directly to the original. -/
theorem filter_sourceRule {rays : List RequestRay} (raw : SourceRule rays) (limit : ℕ) :
    SourceRule (rays.filter (fun r => !(forwardTest limit r))) := by
  apply SourcePriceReduction.sourceRule_filter raw
  intro r _ dropped
  apply forward_represented (limit := limit)
  cases test : forwardTest limit r with
  | true => rfl
  | false => simp [test] at dropped

def row326 : RequestRay := ⟨537243, 497664, 20375434, 18874368⟩

open TriplingPaperOccupancyCensus
open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

set_option maxRecDepth 120000 in
theorem paper_row326 : TriplingMersenneSupport.paperRequests[326]? = some row326 := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 326 = 2+324 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

theorem row326_test : forwardTest 30 row326 = true := by decide +kernel

theorem row326_represented : RepresentedBelow row326 := forward_represented row326_test

/-- The exact two affine endpoints, for every cofactor, at clocks 9 and 20. -/
theorem row326_endpoints (t : ℕ) :
    shortcutStep^[9] (parent row326 t) = 358162+331776*t ∧
    shortcutStep^[20] (9*parent row326 t-1) = 382471+354294*t := by
  constructor
  · change shortcutStep^[9] (20375434+18874368*t) = _
    rw [iterate_on_ray (by decide : 2^9 ∣ 18874368)]
    rfl
  · have physical : 9*parent row326 t-1 = 183378905+169869312*t := by
      change 9*(20375434+18874368*t)-1 = _
      omega
    rw [physical, iterate_on_ray (by decide : 2^20 ∣ 169869312)]
    rfl

theorem row326_old_keep : SourcePriceReduction.keep row326 = true := by decide

theorem row326_live_at_base : liveRay Nat.size row326 20375434 = true := by decide +kernel

#print axioms forward_represented
#print axioms filter_sourceRule
#print axioms paper_row326
#print axioms row326_represented
#print axioms row326_endpoints
#print axioms row326_live_at_base

end CollatzConjecture.ForwardSourceReduction
