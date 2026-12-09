import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingSignedThreeBasin

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1200000

private theorem evenSixGapNegativeLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The cofactor congruent to two modulo four leaves a mixed offset of minus thirteen. -/
theorem triplingEvenSixGapNegative_coordinates {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (r : ℕ) :
    (P (243 * (4 * r + 2) - 7) ↔ P (243 * (4 * r + 2) - 1)) ↔
      (P (729 * r + 364) ↔ P (3 * (729 * r + 364) - 13)) := by
  have hl : shortcutStep^[2] (243 * (4 * r + 2) - 7) = 3 * (729 * r + 364) - 13 := by
    rw [show 243 * (4 * r + 2) - 7 = 479 + 2 ^ 2 * (243 * r) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 479 = 1079 by decide,
      show shortcutSlope 2 479 = 9 by decide]
    omega
  have hr : shortcutStep^[2] (243 * (4 * r + 2) - 1) = 729 * r + 364 := by
    rw [show 243 * (4 * r + 2) - 1 = 485 + 2 ^ 2 * (243 * r) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 485 = 364 by decide,
      show shortcutSlope 2 485 = 3 by decide]
    omega
  exact (iff_congr (evenSixGapNegativeLabel hp hl) (evenSixGapNegativeLabel hp hr)).trans iff_comm

private theorem evenSixGapNegative_cycle (j : ℕ) {a : ℕ} (ha : 5 < a) :
    shortcutStep^[3 * j] (2 ^ (3 * j) * a - 5) = 3 ^ (2 * j) * a - 5 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
      rw [show 3 * (j + 1) = 3 * j + 3 by ring, iterate_add_apply]
      have he : (2 : ℕ) ^ (3 * j + 3) * a = 2 ^ 3 * (2 ^ (3 * j) * a) := by
        rw [pow_add]
        ring
      rw [he]
      have h₀ : 5 < 2 ^ 3 * (2 ^ (3 * j) * a) := by
        exact ha.trans_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ (by positivity)))
      rw [triplingSignedClock_replay (show TriplingSignedClock 5 5 3 2 by decide) h₀]
      rw [mul_left_comm (3 ^ 2), ih (ha.trans_le (Nat.le_mul_of_pos_left _ (by positivity))),
        show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
      ring_nf

def triplingEvenSixGapNegativeExitOffset : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | _ => 10

private theorem evenSixGapNegative_last (s x : ℕ) (hs : s ≤ 2) (hx : 5 < x) :
    shortcutStep^[s] (2 ^ s * x - 5) = 3 ^ s * x - triplingEvenSixGapNegativeExitOffset s := by
  have h : 5 < 2 ^ s * x := hx.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hcheck : TriplingSignedClock 5 (triplingEvenSixGapNegativeExitOffset s) s s := by
    interval_cases s <;> decide
  exact triplingSignedClock_replay hcheck h

/-- The first six shortcuts enter the minus-five cycle. Taking all available
full laps exposes exactly three signed endpoint formulas at binary exit. -/
theorem triplingEvenSixGapNegative_signedExit {j s w : ℕ} (hs : s ≤ 2) (hw : 0 < w) :
    shortcutStep^[6 + 3 * j + s] (3 * (2 ^ (6 + 3 * j + s) * w) - 13) =
      3 ^ s * (3 ^ (4 + 2 * j) * w) - triplingEvenSixGapNegativeExitOffset s := by
  let z := 2 ^ (3 * j + s) * w
  have hz : 0 < z := by dsimp [z]; positivity
  have hstart : 3 * (2 ^ (6 + 3 * j + s) * w) = 2 ^ 6 * (3 * z) := by
    rw [show 6 + 3 * j + s = 6 + (3 * j + s) by ring, pow_add]
    dsimp [z]
    ring
  rw [hstart, show 6 + 3 * j + s = (s + 3 * j) + 6 by ring, iterate_add_apply,
    triplingSignedClock_replay (show TriplingSignedClock 13 5 6 3 by decide)
      (by norm_num; omega : 13 < 2 ^ 6 * (3 * z)), iterate_add_apply]
  have hmid : 3 ^ 3 * (3 * z) = 2 ^ (3 * j) * (3 ^ 4 * (2 ^ s * w)) := by
    dsimp [z]
    rw [pow_add]
    ring
  have hcycleBase : 5 < 3 ^ 4 * (2 ^ s * w) :=
    (show 5 < (3 : ℕ) ^ 4 by decide).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hmid, evenSixGapNegative_cycle j hcycleBase]
  have hlast : 3 ^ (2 * j) * (3 ^ 4 * (2 ^ s * w)) = 2 ^ s * (3 ^ (4 + 2 * j) * w) := by
    rw [pow_add]
    ring
  rw [hlast]
  exact evenSixGapNegative_last s _ hs
    ((show 5 < (3 : ℕ) ^ 4 by decide).trans_le
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ hw)))

/-- Two neighboring minus-five exit phases share the same ordinary visitor
on the stated unbounded cofactor progressions. -/
theorem triplingEvenSixGapNegative_freeContact {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {s a : ℕ}
    (hguard : (s = 0 ∧ a % 32 = 7) ∨ (s ≤ 1 ∧ a % 64 = 47)) :
    P (3 ^ s * (3 * a) - triplingEvenSixGapNegativeExitOffset s) ↔ P (a - 1) := by
  rcases hguard with ⟨rfl, ha⟩ | ⟨hs, ha⟩
  · let k := a / 32
    have ha' : a = 7 + 32 * k := by dsimp [k]; omega
    have hl : shortcutStep^[5] (3 * a - 5) = 2 + 9 * k := by
      rw [ha', show 3 * (7 + 32 * k) - 5 = 16 + 2 ^ 5 * (3 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[5] 16 = 2 by decide,
        show shortcutSlope 5 16 = 3 by decide]
      ring
    have hr : shortcutStep^[5] (a - 1) = 2 + 9 * k := by
      rw [ha', show 7 + 32 * k - 1 = 6 + 2 ^ 5 * k by omega,
        shortcutIterate_add_pow, show shortcutStep^[5] 6 = 2 by decide,
        show shortcutSlope 5 6 = 9 by decide]
    simpa [triplingEvenSixGapNegativeExitOffset] using
      (evenSixGapNegativeLabel hp hl).trans (evenSixGapNegativeLabel hp hr).symm
  · let k := a / 64
    have ha' : a = 47 + 64 * k := by dsimp [k]; omega
    have hr : shortcutStep^[6] (a - 1) = 20 + 27 * k := by
      rw [ha', show 47 + 64 * k - 1 = 46 + 2 ^ 6 * k by omega,
        shortcutIterate_add_pow, show shortcutStep^[6] 46 = 20 by decide,
        show shortcutSlope 6 46 = 27 by decide]
    have hl : shortcutStep^[6] (3 ^ s * (3 * a) - triplingEvenSixGapNegativeExitOffset s) =
        20 + 27 * k := by
      have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl
      · rw [ha', show (3 : ℕ) ^ 0 * (3 * (47 + 64 * k)) -
          triplingEvenSixGapNegativeExitOffset 0 = 136 + 2 ^ 6 * (3 * k) by
            rw [pow_zero, one_mul, show triplingEvenSixGapNegativeExitOffset 0 = 5 from rfl]
            omega,
          shortcutIterate_add_pow, show shortcutStep^[6] 136 = 20 by decide,
          show shortcutSlope 6 136 = 9 by decide]
        ring
      · rw [ha', show (3 : ℕ) ^ 1 * (3 * (47 + 64 * k)) -
          triplingEvenSixGapNegativeExitOffset 1 = 416 + 2 ^ 6 * (9 * k) by
            change 3 * (3 * (47 + 64 * k)) - 7 = 416 + 64 * (9 * k)
            omega,
          shortcutIterate_add_pow, show shortcutStep^[6] 416 = 20 by decide,
          show shortcutSlope 6 416 = 3 by decide]
        ring
    exact (evenSixGapNegativeLabel hp hl).trans (evenSixGapNegativeLabel hp hr).symm

def TriplingEvenSixGapNegativeFreeCovered (t : ℕ) : Prop :=
  ∃ r j s w : ℕ, t = 4 * r + 2 ∧ 729 * r + 364 = 2 ^ (6 + 3 * j + s) * w ∧
    Odd w ∧ 5 ≤ j + s ∧
    ((s = 0 ∧ (3 ^ (3 + 2 * j) * w) % 32 = 7) ∨
      (s ≤ 1 ∧ (3 ^ (3 + 2 * j) * w) % 64 = 47))

/-- The negative exit closes at the original allowance by an ordinary visitor
on each arm. The binary height and the cofactor both vary without bound. -/
theorem triplingAgreement_of_evenSixGapNegativeFreeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (h : TriplingEvenSixGapNegativeFreeCovered t)
    (hbudget : 32 * t - 1 ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (243 * t - 7) ↔ P (243 * t - 1) := by
  obtain ⟨r, j, s, w, rfl, hv, hw, hmin, hguard⟩ := h
  let V := 729 * r + 364
  let k := 3 + 2 * j
  let n := 2 ^ k * w - 1
  let a := 3 ^ k * w
  have hs : s ≤ 2 := by rcases hguard with h₁ | h₂ <;> omega
  have hh : k + 8 ≤ 6 + 3 * j + s := by dsimp [k]; omega
  have hK : 0 < 2 ^ k * w := Nat.mul_pos (by positivity) hw.pos
  have hn : 0 < n := by
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hp2 : (2 : ℕ) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    dsimp [n]
    exact Nat.sub_pos_of_lt (hp2.trans (Nat.le_mul_of_pos_right _ hw.pos))
  have hsize : 256 * (2 ^ k * w) ≤ V := by
    rw [show V = 2 ^ (6 + 3 * j + s) * w from hv]
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
    rw [pow_add, show (2 : ℕ) ^ 8 = 256 by decide, mul_comm (2 ^ k)] at h
    simpa only [mul_assoc] using Nat.mul_le_mul_right w h
  have hcost : 38 * (2 ^ k * w) < 32 * (4 * r + 2) - 1 := by
    dsimp [V] at hsize
    omega
  have hwPrice : 38 * w < W b := by
    have hsmall : w ≤ (2 : ℕ) ^ k * w := Nat.le_mul_of_pos_left _ (by positivity)
    exact ((Nat.mul_le_mul_left 38 hsmall).trans_lt hcost).trans_le hbudget
  have hnPrice : 38 * n < W b := by
    exact ((Nat.mul_le_mul_left 38 (Nat.sub_le _ _)).trans_lt hcost).trans_le hbudget
  have hx : 3 ^ (4 + 2 * j) * w = 3 * a := by
    dsimp [a, k]
    rw [show 4 + 2 * j = 1 + (3 + 2 * j) by ring, pow_add]
    ring
  have hupper := triplingEvenSixGapNegative_signedExit (j := j) hs hw.pos
  rw [← hv, hx] at hupper
  have hleft : P V ↔ P 1 := by
    have hsteps : shortcutStep^[6 + 3 * j + s] V = w := by
      rw [show V = 2 ^ (6 + 3 * j + s) * w from hv]
      exact shortcutFork_halvings _ _
    exact (evenSixGapNegativeLabel hp hsteps).trans
      (TriplingInitialInterval38.initial_interval hp hW hbelow hw.pos hwPrice)
  have hright : P (3 * V - 13) ↔ P 1 :=
    (evenSixGapNegativeLabel hp hupper).trans
      ((triplingEvenSixGapNegative_freeContact hp hguard).trans
        ((evenSixGapNegativeLabel hp (adaptive_odd_shift k w hw.pos)).symm.trans
          (TriplingInitialInterval38.initial_interval hp hW hbelow hn hnPrice)))
  exact (triplingEvenSixGapNegative_coordinates hp r).mpr (hleft.trans hright.symm)

#print axioms triplingEvenSixGapNegative_coordinates
#print axioms triplingEvenSixGapNegative_signedExit
#print axioms triplingEvenSixGapNegative_freeContact
#print axioms triplingAgreement_of_evenSixGapNegativeFreeCovered

end CollatzConjecture
