import Collatz.Community.Ledger.HeightOneStopWordPrice
import Collatz.Community.Ledger.OneFamilySparse2828StopPayment

namespace CollatzConjecture.OneFamilySparse2828StopWordBuyer
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer)
open OneFamilySparse2828UnitBuyer (issued)
open OneFamilySparse2828StopPayment (first Cheap)
open HeightOneStopWordPrice (odds)

/-- The guard uses the actual number of odd values before the selected clock. -/
def Fits (H z h : ℕ) : Prop :=
  let o := odds z h
  81*196609*3^o < 8192*2^h ∧
  8192*2^h*196609*(3^o - 2^o) ≤ (8192*2^h - 81*196609*3^o)*(16*2^H)*2^o

private theorem positive_step (x : ℕ) (pos : 0 < x) : 0 < shortcutStep x := by
  unfold shortcutStep
  split_ifs with even
  · have := Nat.even_iff.mp even
    omega
  · omega

private theorem positive_word (z : ℕ) (pos : 0 < z) (h : ℕ) : 0 < shortcutStep^[h] z := by
  induction h with
  | zero => exact pos
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact positive_step _ ih

theorem price_floor (t H M : ℕ) (unit_pos : 0 < M)
    (unit : 15968411 + 14348907*(273969519 + 536870912*t) = 2^H*M) :
    16*2^H ≤ buyer t := by
  have h := Nat.mul_le_mul_left (2^H) (show 1 ≤ M by omega)
  rw [Nat.mul_one, ← unit] at h
  unfold buyer
  omega

theorem funded {t z h H : ℕ} (pos : 0 < z) (drop : z < issued t)
    (floor : 16*2^H ≤ buyer t) (ok : Fits H z h) : Cheap t z := by
  obtain ⟨factor,margin⟩ := ok
  have tar := OneFamilySparse2828StopPayment.tariff t
  have strict : 8192*z < 81*buyer t := by omega
  exact ⟨shortcutStep^[h] z,h,0,positive_word _ pos h,
    HeightOneStopWordPrice.interval_price z h H (buyer t) strict floor factor margin,rfl⟩

theorem original (t H M : ℕ) (unit_pos : 0 < M)
    (unit : 15968411 + 14348907*(273969519 + 536870912*t) = 2^H*M)
    (witness : ∀ z, first (issued t) (Nat.size (issued t)) (issued t) = some z →
      ∃ h, Fits H z h) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  apply OneFamilySparse2828StopPayment.original t _ inv below
  intro z found
  obtain ⟨hz,lt,_⟩ := OneFamilySparse2828StopPayment.first_sound inv _ _ _ _ found
  obtain ⟨h,hfit⟩ := witness z found
  exact funded hz lt (price_floor t H M unit_pos unit) hfit

#print axioms price_floor
#print axioms funded
#print axioms original
end CollatzConjecture.OneFamilySparse2828StopWordBuyer
