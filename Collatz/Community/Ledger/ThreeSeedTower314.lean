import Collatz.Community.Ledger.ThreeSeedTowerCore
import Mathlib.Tactic

/-!
# Seed tower 314 -> 224 at the original Three rank (seed `278/3`), every depth

Instance of `ThreeSeedTowerCore.seed_tower` (note n-b940b3dd76, section 3(a)). The parents
`x = (278 + 4^(g+11) w)/3` (row 314, own height 2) with helper `B = 1 + 3^(g+8) w` (row 224),
for EVERY `g ≥ 0` (depth `j = g + 4`). Disjoint from `ThreeOriginalPrices.q314_original`
(heights `a ≥ 73`). Share of row 314: `Σ_{j≥4} 2^-(14+2j) = (4/3)·2^-22` (counted in the note,
not in Lean).
-/

namespace CollatzConjecture.ThreeSeedTower314

open CollatzConjecture.ThreeSeedTowerCore

theorem word314_low : qrun 3 13 278 = (3, 4) := by decide +kernel

theorem word314_upp : qrun 3 21 (9 * 278 - 3) = (3, 7) := by decide +kernel

/-! Pure arithmetic for `seed314`, one small `omega` problem per lemma. -/

theorem a314_x9 (x V : ℕ) (hx : 3 * x = 278 + 4194304 * V)
    (hrow : (278 + 4194304 * V) % 27 = 3) : x % 9 = 1 := by
  have h1 : 3 * x % 27 = 3 := (congrArg (· % 27) hx).trans hrow
  have h2 : 3 * (x % 9) = 3 * 1 := (Nat.mul_mod_mul_left 3 x 9).symm.trans h1
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

theorem a314_x32 (x V : ℕ) (hx : 3 * x = 278 + 4194304 * V) : x % 32 = 18 := by omega

theorem a314_x288 (x : ℕ) (h9 : x % 9 = 1) (h32 : x % 32 = 18) : x % 288 = 82 := by omega

theorem a314_B (U B : ℕ) (h32 : 6561 * U % 32 = 19) (hB : B = 1 + 6561 * U) :
    B % 288 = 244 := by omega

theorem a314_B32 (B : ℕ) (h : B % 288 = 244) : B % 32 = 20 := by omega

theorem a314_Bpos (U B : ℕ) (hB : B = 1 + 6561 * U) : 0 < B := by omega

theorem a314_lt (x U V B : ℕ) (hUV : U ≤ V) (hx : 3 * x = 278 + 4194304 * V)
    (hB : B = 1 + 6561 * U) : B < x := by omega

theorem arith314 (x U V B : ℕ) (hUV : U ≤ V) (hx : 3 * x = 278 + 4194304 * V)
    (hrow : (278 + 4194304 * V) % 27 = 3) (h32 : 6561 * U % 32 = 19)
    (hB : B = 1 + 6561 * U) :
    x % 288 = 82 ∧ B % 288 = 244 ∧ 0 < B ∧ B < x ∧ B % 32 = 20 :=
  ⟨a314_x288 x (a314_x9 x V hx hrow) (a314_x32 x V hx), a314_B U B h32 hB, a314_Bpos U B hB,
    a314_lt x U V B hUV hx hB, a314_B32 B (a314_B U B h32 hB)⟩

theorem depth314 (g : ℕ) : 7 + 1 ≤ 4 + (g + 4) := by omega

set_option maxHeartbeats 1000000 in
/-- **Seed `278/3`, every depth `j = g + 4`** (row 314 to row 224). Words:
`HOHOOHHHHOHHH` (4 odd of 13) for the seed and `OHOHOHHHHHHOOHOHHOHHH` (7 odd of 21) for
`9·seed - 1`. For every `g` and `w` with the two congruences, the parent `x` with
`3 * x = 278 + 4 ^ (g + 11) w` lies in row 314, the helper `B = 1 + 3^(g+8) w` lies in row 224,
`B < x`, the clocks meet, and `Q x ↔ Q B` for every shortcut-invariant `P`. -/
theorem seed314 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (g w x B : ℕ) (hrow : (278 + 4 ^ (g + 11) * w) % 27 = 3)
    (h32 : 3 ^ (g + 8) * w % 32 = 19)
    (hx : 3 * x = 278 + 4 ^ (g + 11) * w) (hB : B = 1 + 3 ^ (g + 8) * w) :
    x % 288 = 82 ∧ B % 288 = 244 ∧ 0 < B ∧ B < x ∧
      shortcutStep^[2 * g + 25] x = (3 * B + 4) / 8 ∧
      shortcutStep^[3] B = (3 * B + 4) / 8 ∧
      shortcutStep^[2 * g + 26] (9 * x - 1) = (81 * B - 4) / 16 ∧
      shortcutStep^[4] (9 * B - 1) = (81 * B - 4) / 16 ∧
      (P x ↔ P B) ∧ (P (9 * x - 1) ↔ P (9 * B - 1)) ∧
      ((P x ↔ P (9 * x - 1)) ↔ (P B ↔ P (9 * B - 1))) := by
  have e : (2 : ℕ) ^ (13 + 2 * (g + 4) + 1) = 4 ^ (g + 11) := by
    rw [show 13 + 2 * (g + 4) + 1 = 2 * (g + 11) by ring, pow_mul]; norm_num
  have hxs : 3 * x = 278 + 2 ^ (13 + 2 * (g + 4) + 1) * w := by rw [e]; exact hx
  have hBs : 3 * B = 3 + 3 ^ (4 + (g + 4) + 1) * w := by
    rw [hB]; ring
  obtain ⟨U, hU⟩ : ∃ U, 3 ^ g * w = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, 4 ^ g * w = V := ⟨_, rfl⟩
  have hUV : U ≤ V := by
    rw [← hU, ← hV]; exact Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) g)
  have h3 : 3 ^ (g + 8) * w = 6561 * U := by rw [← hU]; ring
  have h4 : 4 ^ (g + 11) * w = 4194304 * V := by rw [← hV]; ring
  have hx' : 3 * x = 278 + 4194304 * V := by rw [hx, h4]
  have hrow' : (278 + 4194304 * V) % 27 = 3 := by rw [← h4]; exact hrow
  have h32' : 6561 * U % 32 = 19 := by rw [← h3]; exact h32
  have hB' : B = 1 + 6561 * U := by rw [hB, h3]
  obtain ⟨hxr, hBr, hBpos, hBx, hB32⟩ := arith314 x U V B hUV hx' hrow' h32' hB'
  obtain ⟨-, -, r3, r4, r5, r6, r7, r8, r9⟩ :=
    seed_tower hp (q := 3) (a := 278) (l1 := 13) (o1 := 4) (l2 := 21) (o2 := 7)
      (by norm_num) (by norm_num) word314_low word314_upp (by norm_num) (g + 4) w x B
      (depth314 g) hxs hBs hB32
  rw [show 13 + 2 * (g + 4) + 4 = 2 * g + 25 by ring] at r3
  rw [show 13 + 2 * (g + 4) + 5 = 2 * g + 26 by ring] at r5
  exact ⟨hxr, hBr, hBpos, hBx, r3, r4, r5, r6, r7, r8, r9⟩

#print axioms arith314
#print axioms seed314

end CollatzConjecture.ThreeSeedTower314
