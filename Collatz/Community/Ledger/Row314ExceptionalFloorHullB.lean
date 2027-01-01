import Collatz.Community.Ledger.Row314ExceptionalFloorHullRowsB

/-!
Part B of the exact Floor hull of the 21 b729_288 donor lines (Part A: `Row314ExceptionalFloorHull`).

* `tower_class`: on donor line `D j`, the 127-clause equation `D j w = 36658+82944*t` together with
  `Foot (65170+147456*t)` forces `ReceiptClass j w`.  Per row: `w = w0+M*s`, `t = t0+dt*s`
  (`towerParam`); `foot_check` kills every Foot gate except the 5 `selectedGates`; selected gate `i`
  forces `s ≡ s0 (mod period/M)` by an explicit inverse certificate `u*B = G+gs*m`, i.e. receipt class `i`.
* `floor_iff`: `Floor LowDonors (D j w) ↔ ReceiptClass j w ∨ (j=16 ∧ w%1594323=1567370)`.
-/

namespace CollatzConjecture.Row314ExceptionalFloorHull
open ThreeHeightSixGateCertificates (Form value)
open Row314ExceptionalBatchRefined (rim)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

set_option maxRecDepth 40000
set_option maxHeartbeats 0


/-- The 127-clause arm on donor line `D j` forces a receipt class. -/
theorem tower_class {j : Fin 21} {w t : ℕ} (eq : D j w = 36658 + 82944*t)
    (foot : Row314FootRank.Foot (65170 + 147456*t)) : ReceiptClass j w := by
  revert eq foot
  match j with
  | ⟨0,_⟩ => exact fun eq foot => tower_row_0 eq foot
  | ⟨1,_⟩ => exact fun eq foot => tower_row_1 eq foot
  | ⟨2,_⟩ => exact fun eq foot => tower_row_2 eq foot
  | ⟨3,_⟩ => exact fun eq foot => tower_row_3 eq foot
  | ⟨4,_⟩ => exact fun eq foot => tower_row_4 eq foot
  | ⟨5,_⟩ => exact fun eq foot => tower_row_5 eq foot
  | ⟨6,_⟩ => exact fun eq foot => tower_row_6 eq foot
  | ⟨7,_⟩ => exact fun eq foot => tower_row_7 eq foot
  | ⟨8,_⟩ => exact fun eq foot => tower_row_8 eq foot
  | ⟨9,_⟩ => exact fun eq foot => tower_row_9 eq foot
  | ⟨10,_⟩ => exact fun eq foot => tower_row_10 eq foot
  | ⟨11,_⟩ => exact fun eq foot => tower_row_11 eq foot
  | ⟨12,_⟩ => exact fun eq foot => tower_row_12 eq foot
  | ⟨13,_⟩ => exact fun eq foot => tower_row_13 eq foot
  | ⟨14,_⟩ => exact fun eq foot => tower_row_14 eq foot
  | ⟨15,_⟩ => exact fun eq foot => tower_row_15 eq foot
  | ⟨16,_⟩ => exact fun eq foot => tower_row_16 eq foot
  | ⟨17,_⟩ => exact fun eq foot => tower_row_17 eq foot
  | ⟨18,_⟩ => exact fun eq foot => tower_row_18 eq foot
  | ⟨19,_⟩ => exact fun eq foot => tower_row_19 eq foot
  | ⟨20,_⟩ => exact fun eq foot => tower_row_20 eq foot
  | ⟨n+21,h⟩ => exact absurd h (by omega)

/-- The exact Floor hull of the 21 donor lines. -/
theorem floor_iff (j : Fin 21) (w : ℕ) :
    Floor LowDonors (D j w) ↔ ReceiptClass j w ∨ (j = 16 ∧ w % 1594323 = 1567370) := by
  constructor
  · rintro (low | ⟨t,eq,foot⟩ | img)
    · rcases low with c | jn | d | v
      · exact (called_false c).elim
      · exact Or.inr (joint_class jn)
      · exact (direct_false d).elim
      · exact (virtual_false v).elim
    · refine Or.inl (tower_class (t:=t) ?_ ?_)
      · rw [eq]
        change 82+288*(127+288*t) = _
        ring
      · have e : 65170+147456*t = 82+288*(226+512*t) := by ring
        rw [e]
        exact foot
    · exact (image_false img).elim
  · rintro (r | ⟨rfl,hw⟩)
    · exact floor_of_receipt r
    · obtain ⟨v,rfl⟩ : ∃ v, w = 1567370+1594323*v := ⟨w/1594323,by omega⟩
      exact floor_of_extra

#print axioms tower_class
#print axioms floor_iff

end CollatzConjecture.Row314ExceptionalFloorHull
