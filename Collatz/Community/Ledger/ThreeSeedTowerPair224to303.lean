import Collatz.Community.Ledger.ThreeSeedTowerPair
import Mathlib.Tactic

/-!
# A two-seed tower INTO row 303 at the original Three rank: source `1972/9` (row 224),
# target `11467` (row 303), every depth

Instance of `ThreeSeedTowerPair.pair_tower`. Source seed `1972/9`: words `(11, 2)` and `(19, 5)`;
target centre `11467` (row 303): its orbit reaches `1` in 47 steps (21 odd), and
`9·11467 - 1 = 103202` in 55 steps (24 odd). Both seeds have `Δτ = -2`.
For EVERY `g ≥ 0` and `u` with `(1972 + 2^(2g+65) u) ≡ 9 (mod 81)`: the row-224 parent
`x = (1972 + 2^(2g+65) u)/9` and the row-303 parent `B = 11467 + 2^(2g+55)·9u` satisfy
`T^[2g+65] x = T^[2g+55] B`, `T^[2g+65] (9x-1) = T^[2g+55] (9B-1)`, `B < x`, hence
`Q x ↔ Q B`. Lap counts: source lower `j = g + 27`, target lower `k = g + 4`, upper `g + 23`, `g`.
-/

namespace CollatzConjecture.ThreeSeedTowerPair224to303

open CollatzConjecture.ThreeSeedTowerCore CollatzConjecture.ThreeSeedTowerPair

theorem w224_low : qrun 9 11 1972 = (9, 2) := by decide +kernel
theorem w224_upp : qrun 9 19 (9 * 1972 - 9) = (9, 5) := by decide +kernel
theorem w303_low : qrun 1 47 11467 = (1, 21) := by decide +kernel
theorem w303_upp : qrun 1 55 (9 * 11467 - 1) = (1, 24) := by decide +kernel

/-! Pure arithmetic for `pair224to303`, one small `omega` problem per lemma. -/

theorem b_x9 (x Z : ℕ) (hx : 9 * x = 1972 + 1024 * Z) (hrow : (1972 + 1024 * Z) % 81 = 9) :
    x % 9 = 1 := by
  have h1 : 9 * x % 81 = 9 := (congrArg (· % 81) hx).trans hrow
  have h2 : 9 * (x % 9) = 9 * 1 := (Nat.mul_mod_mul_left 9 x 9).symm.trans h1
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

theorem b_x32 (x Z : ℕ) (hx : 9 * x = 1972 + 1024 * Z) : x % 32 = 20 := by omega

theorem b_x288 (x : ℕ) (h9 : x % 9 = 1) (h32 : x % 32 = 20) : x % 288 = 244 := by omega

theorem b_Z (Z : ℕ) (hZ : Z % 128 = 0) (hrow : (1972 + 1024 * Z) % 81 = 9) : 128 ≤ Z := by
  omega

theorem b_B (Z B : ℕ) (hZ : Z % 128 = 0) (hB : B = 11467 + 9 * Z) : B % 144 = 91 := by omega

theorem b_Bpos (Z B : ℕ) (hB : B = 11467 + 9 * Z) : 0 < B := by omega

theorem b_lt (x Z B : ℕ) (hZ1 : 128 ≤ Z) (hx : 9 * x = 1972 + 1024 * Z)
    (hB : B = 11467 + 9 * Z) : B < x := by omega

theorem arith224to303 (x Z B : ℕ) (hZ : Z % 128 = 0) (hx : 9 * x = 1972 + 1024 * Z)
    (hrow : (1972 + 1024 * Z) % 81 = 9) (hB : B = 11467 + 9 * Z) :
    x % 288 = 244 ∧ B % 144 = 91 ∧ 0 < B ∧ B < x :=
  ⟨b_x288 x (b_x9 x Z hx hrow) (b_x32 x Z hx), b_B Z B hZ hB, b_Bpos Z B hB,
    b_lt x Z B (b_Z Z hZ hrow) hx hB⟩

set_option maxHeartbeats 1000000 in
/-- **224 -> 303, every depth `g`.** -/
theorem pair224to303 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (g u x B : ℕ) (hrow : (1972 + 2 ^ (2 * g + 65) * u) % 81 = 9)
    (hx : 9 * x = 1972 + 2 ^ (2 * g + 65) * u) (hB : B = 11467 + 2 ^ (2 * g + 55) * (9 * u)) :
    x % 288 = 244 ∧ B % 144 = 91 ∧ 0 < B ∧ B < x ∧
      shortcutStep^[2 * g + 65] x = shortcutStep^[2 * g + 55] B ∧
      shortcutStep^[2 * g + 65] (9 * x - 1) = shortcutStep^[2 * g + 55] (9 * B - 1) ∧
      (P x ↔ P B) ∧ (P (9 * x - 1) ↔ P (9 * B - 1)) ∧
      ((P x ↔ P (9 * x - 1)) ↔ (P B ↔ P (9 * B - 1))) := by
  have hx' : 9 * x = 1972 + 2 ^ (11 + 2 * (g + 27) + 0) * u := by
    rw [show 11 + 2 * (g + 27) + 0 = 2 * g + 65 by ring]; exact hx
  have hB' : 1 * B = 11467 + 2 ^ (47 + 2 * (g + 4) + 0) * (9 * u) := by
    rw [show 47 + 2 * (g + 4) + 0 = 2 * g + 55 by ring, one_mul]; exact hB
  obtain ⟨Z, hZdef⟩ : ∃ Z, 2 ^ (2 * g + 55) * u = Z := ⟨_, rfl⟩
  have hZ : Z % 128 = 0 := Nat.mod_eq_zero_of_dvd ⟨2 ^ (2 * g + 48) * u, by rw [← hZdef]; ring⟩
  have e65 : 2 ^ (2 * g + 65) * u = 1024 * Z := by rw [← hZdef]; ring
  have hxZ : 9 * x = 1972 + 1024 * Z := by rw [hx, e65]
  have hrowZ : (1972 + 1024 * Z) % 81 = 9 := by rw [← e65]; exact hrow
  have hBZ : B = 11467 + 9 * Z := by rw [hB, ← hZdef]; ring
  obtain ⟨hxr, hBr, hBpos, hBx⟩ := arith224to303 x Z B hZ hxZ hrowZ hBZ
  obtain ⟨r1, r2, r3, r4, r5⟩ :=
    pair_tower hp (q := 9) (a := 1972) (l1 := 11) (o1 := 2) (l2 := 19) (o2 := 5)
      (r := 1) (c := 11467) (m1 := 47) (p1 := 21) (m2 := 55) (p2 := 24)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) w224_low w224_upp w303_low w303_upp
      (g + 27) (g + 4) (g + 23) g 0 0 u (9 * u) x B hx' hB' (by ring) (by ring) (by ring)
      (by ring)
  rw [show 11 + 2 * (g + 27) = 2 * g + 65 by ring,
    show 47 + 2 * (g + 4) = 2 * g + 55 by ring] at r1
  rw [show 19 + 2 * (g + 23) = 2 * g + 65 by ring,
    show 55 + 2 * g = 2 * g + 55 by ring] at r2
  exact ⟨hxr, hBr, hBpos, hBx, r1, r2, r3, r4, r5⟩

#print axioms arith224to303
#print axioms pair224to303

end CollatzConjecture.ThreeSeedTowerPair224to303
