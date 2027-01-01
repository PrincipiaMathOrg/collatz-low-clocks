set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2159.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2159, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2159 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2159.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2159

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 2159: u = 0 + 2159*2 = 4318, B = 2487250, arrivals 61/96. -/
theorem cell0_arrivals :
    iter 61 2487250 = 1 ∧ iter 96 22385249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2487250 ↔ P 22385249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2487250 ≠ iter k 22385249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2159: u = 1 + 2159*4 = 8637, B = 4974994, arrivals 78/127. -/
theorem cell1_arrivals :
    iter 78 4974994 = 1 ∧ iter 127 44774945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4974994 ↔ P 44774945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4974994 ≠ iter k 44774945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2159: u = 7 + 2159*8 = 17279, B = 9952786, arrivals 79/182. -/
theorem cell2_arrivals :
    iter 79 9952786 = 1 ∧ iter 182 89575073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9952786 ↔ P 89575073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9952786 ≠ iter k 89575073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2159: u = 11 + 2159*16 = 34555, B = 19903762, arrivals 110/129. -/
theorem cell3_arrivals :
    iter 110 19903762 = 1 ∧ iter 129 179133857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19903762 ↔ P 179133857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19903762 ≠ iter k 179133857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2159: u = 19 + 2159*32 = 69107, B = 39805714, arrivals 184/100. -/
theorem cell4_arrivals :
    iter 184 39805714 = 1 ∧ iter 100 358251425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39805714 ↔ P 358251425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 39805714 = iter 183 358251425 := by
  decide +kernel
/-- Cell 5 at j = 2159: u = 3 + 2159*64 = 138179, B = 79591186, arrivals 128/101. -/
theorem cell5_arrivals :
    iter 128 79591186 = 1 ∧ iter 101 716320673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79591186 ↔ P 716320673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79591186 ≠ iter k 716320673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2159: u = 99 + 2159*128 = 276451, B = 159235858, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 159235858 = 1 ∧ iter 113 1433122721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159235858 ↔ P 1433122721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 8511770. -/
theorem cell6_meet : iter 28 159235858 = iter 28 1433122721 := by
  decide +kernel
/-- Cell 7 at j = 2159: u = 35 + 2159*256 = 552739, B = 318377746, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 318377746 = 1 ∧ iter 133 2865399713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318377746 ↔ P 2865399713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 71715881. -/
theorem cell7_meet : iter 18 318377746 = iter 18 2865399713 := by
  decide +kernel
/-- Cell 8 at j = 2159: u = 419 + 2159*512 = 1105827, B = 636956434, arrivals 134/142. -/
theorem cell8_arrivals :
    iter 134 636956434 = 1 ∧ iter 142 5732607905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636956434 ↔ P 5732607905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 636956434 = iter 141 5732607905 := by
  decide +kernel
/-- Cell 9 at j = 2159: u = 675 + 2159*1024 = 2211491, B = 1273818898, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1273818898 = 1 ∧ iter 124 11464370081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1273818898 ↔ P 11464370081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 255917. -/
theorem cell9_meet : iter 63 1273818898 = iter 63 11464370081 := by
  decide +kernel
/-- Cell 10 at j = 2159: u = 163 + 2159*2048 = 4421795, B = 2546954002, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 2546954002 = 1 ∧ iter 133 22922586017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2546954002 ↔ P 22922586017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 11540. -/
theorem cell10_meet : iter 97 2546954002 = iter 97 22922586017 := by
  decide +kernel
/-- Cell 11 at j = 2159: u = 1187 + 2159*4096 = 8844451, B = 5094403858, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 5094403858 = 1 ∧ iter 137 45849634721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5094403858 ↔ P 45849634721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 182162. -/
theorem cell11_meet : iter 75 5094403858 = iter 75 45849634721 := by
  decide +kernel
/-- Cell 12 at j = 2159: u = 7331 + 2159*8192 = 17693859, B = 10191662866, arrivals 187/127. -/
theorem cell12_arrivals :
    iter 187 10191662866 = 1 ∧ iter 127 91724965793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10191662866 ↔ P 91724965793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 10191662866 = iter 186 91724965793 := by
  decide +kernel
/-- Cell 13 at j = 2159: u = 3235 + 2159*16384 = 35376291, B = 20376743698, arrivals 128/128. -/
theorem cell13_arrivals :
    iter 128 20376743698 = 1 ∧ iter 128 183390693281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20376743698 ↔ P 183390693281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 7179887. -/
theorem cell13_meet : iter 40 20376743698 = iter 40 183390693281 := by
  decide +kernel
/-- Cell 14 at j = 2159: u = 11427 + 2159*32768 = 70757539, B = 40756342546, arrivals 148/221. -/
theorem cell14_arrivals :
    iter 148 40756342546 = 1 ∧ iter 221 366807082913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40756342546 ↔ P 366807082913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40756342546 ≠ iter k 366807082913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2159: u = 27811 + 2159*131072 = 283012259, B = 163015061266, arrivals 261/261. -/
theorem cell16_arrivals :
    iter 261 163015061266 = 1 ∧ iter 261 1467135551393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163015061266 ↔ P 1467135551393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 3234620. -/
theorem cell16_meet : iter 60 163015061266 = iter 60 1467135551393 := by
  decide +kernel
/-- Cell 17 at j = 2159: u = 224419 + 2159*262144 = 566193315, B = 326127349522, arrivals 197/113. -/
theorem cell17_arrivals :
    iter 197 326127349522 = 1 ∧ iter 113 2935146145697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326127349522 ↔ P 2935146145697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 326127349522 = iter 196 2935146145697 := by
  decide +kernel
/-- Cell 18 at j = 2159: u = 93347 + 2159*524288 = 1132031139, B = 652049936146, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 652049936146 = 1 ∧ iter 144 5868449425313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652049936146 ↔ P 5868449425313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 119, value 1541. -/
theorem cell18_meet : iter 119 652049936146 = iter 119 5868449425313 := by
  decide +kernel
/-- Cell 28 at j = 2159: u = 409824419 + 2159*452984832 = 978404076707, B = 563560748183314, arrivals 138/260. -/
theorem cell28_arrivals :
    iter 138 563560748183314 = 1 ∧ iter 260 5072046733649825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563560748183314 ↔ P 5072046733649825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 563560748183314 = iter 259 5072046733649825 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2159: [0, 1, 2, 3, 5, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2487250 ≠ iter k 22385249 ∧
    iter k 4974994 ≠ iter k 44774945 ∧
    iter k 9952786 ≠ iter k 89575073 ∧
    iter k 19903762 ≠ iter k 179133857 ∧
    iter k 79591186 ≠ iter k 716320673 ∧
    iter k 40756342546 ≠ iter k 366807082913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2159
