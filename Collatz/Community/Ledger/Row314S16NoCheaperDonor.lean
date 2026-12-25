import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
No cheaper D/S/C donor wholly inside S16 (lean-9e1096725bd9),
repair landing: the part was closed citing this path before the
original draft (note n-e5f08f4344, local PASS only) had landed;
this file lands the arithmetic core now so the record is true.

Encoding follows n-e5f08f4344: `V2Eq16 x := 65536 ∣ x ∧ ¬ 131072 ∣ x`,
`B16 t = 18796690 + 75497472 * t`,
`InS16 d := ∃ q, d = 82 + 576 * q ∧ V2Eq16 (37 + 243 * q)`.
No callback is discharged; actual S16 payment/helper receipts and
callback discharge remain open.
-/

namespace Row314S16NoCheaperDonor

def V2Eq16 (x : Nat) : Prop := 65536 ∣ x ∧ ¬ 131072 ∣ x

def B16 (t : Nat) : Nat := 18796690 + 75497472 * t

def InS16 (d : Nat) : Prop := ∃ q : Nat, d = 82 + 576 * q ∧ V2Eq16 (37 + 243 * q)

set_option maxHeartbeats 1600000 in
/-- `v2(37 + 243q) = 16` forces `q ≡ 32633 (mod 131072)`. -/
theorem q_mod_of_v2eq16 {q : Nat} (h : V2Eq16 (37 + 243 * q)) :
    q % 131072 = 32633 := by
  obtain ⟨⟨m, hm⟩, hnot⟩ := h
  have hm_odd : m % 2 = 1 := by
    by_contra hc
    apply hnot
    use m / 2
    omega
  omega

/-- Hence `q ≥ 32633`. -/
theorem q_ge_of_v2eq16 {q : Nat} (h : V2Eq16 (37 + 243 * q)) :
    32633 ≤ q := by
  have := q_mod_of_v2eq16 h
  omega

/-- No cheaper donor wholly in S16: already at `t = 0`, membership
forces `a ≥ 82 + 576 * 32633 = B16 0`. -/
theorem no_cheaper_wholly {a sigma : Nat}
    (ha : a < B16 0)
    (hwholly : ∀ t : Nat, InS16 (a + sigma * t)) : False := by
  obtain ⟨q, hq, hv⟩ := hwholly 0
  have hge := q_ge_of_v2eq16 hv
  simp [B16] at ha
  omega

/-- S-type slope exceeds the S16 step. -/
theorem s_type_slope_not_cheaper : 75497472 < 5804752896 := by omega

#print axioms q_mod_of_v2eq16
#print axioms no_cheaper_wholly

end Row314S16NoCheaperDonor
