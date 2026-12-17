import Collatz.Community.Ledger.TriplingSpectrumHeightBand
import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.TriplingSparseLowerLabel
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-! Physical endpoints and the original Step for a funded height at a sparse-family parent. -/
namespace CollatzConjecture.TriplingSpectrumAudit
open Function
open private odd_tower even_tower iter_pos from Collatz.Community.Ledger.TriplingForwardEndpointResidual

/-- Every funded height yields a positive witness on the actual shortcut orbit
with the exact clock and the original comparison price. -/
theorem funded_upper_orbit {B a H : ℕ} (pos : 0 < B) (paid : Funded B a H) :
    ∃ y, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[a+H+1] y = 9*B-1 := by
  obtain ⟨u,y,up,yp,ter,dy,fee⟩ := paid
  have start : y = 2^H*u-1 := by omega
  have stop : 3^H*u-1 = 2^a*(6*B-1) := by omega
  refine ⟨y,yp,fee,?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_add_apply, start,
    odd_tower H u up, stop, even_tower a (6*B-1), shortcutStep,
    ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

set_option maxHeartbeats 1500000 in
/-- For any shell with the specified dyadic congruence, the hosted clock-81
theorem and one funded upper word give the literal bounded-rank Step. -/
theorem funded_original_step (k a H : ℕ)
    (binary : 2^81 ∣ 27*(10+144*k)+2) (paid : Funded (10+144*k) a H) :
    let B := 10+144*k
    (0 < shortcutStep^[81] B ∧ 196609*shortcutStep^[81] B < B) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  let B := 10+144*k
  have pos : 0 < B := Nat.add_pos_left (by decide : 0<10) _
  obtain ⟨q,eq⟩ := binary
  have shape : 27*B+2 = 16*(2^77*q) := by
    change 27*(10+144*k)+2 = _
    rw [eq,←Nat.mul_assoc]
    rfl
  have lower := (TriplingSparseLowerLabel.first_label B (2^77*q) shape ⟨q,rfl⟩).1
  have lowerPos := iter_pos 81 B pos
  obtain ⟨y,yp,fee,orbit⟩ := funded_upper_orbit pos paid
  refine ⟨⟨lowerPos,lower⟩, ?_⟩
  intro P hp _ labels
  have left := (TriplingResidualFirstPassage.label hp 81 B).trans (labels _ lowerPos lower.le)
  have upper := TriplingResidualFirstPassage.label hp (a+H+1) y
  rw [orbit] at upper
  exact left.trans ((labels y yp fee).symm.trans upper)

#print axioms funded_upper_orbit
#print axioms funded_original_step

end CollatzConjecture.TriplingSpectrumAudit
