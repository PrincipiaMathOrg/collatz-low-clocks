set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2825.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2825, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2825 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2825.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2825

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










/-- Cell 0 at j = 2825: u = 0 + 2825*2 = 5650, B = 3254482, arrivals 220/79. -/
theorem cell0_arrivals :
    iter 220 3254482 = 1 ∧ iter 79 29290337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3254482 ↔ P 29290337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3254482 ≠ iter k 29290337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2825: u = 1 + 2825*4 = 11301, B = 6509458, arrivals 145/137. -/
theorem cell1_arrivals :
    iter 145 6509458 = 1 ∧ iter 137 58585121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6509458 ↔ P 58585121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6509458 = iter 144 58585121 := by
  decide +kernel
/-- Cell 2 at j = 2825: u = 7 + 2825*8 = 22607, B = 13021714, arrivals 138/81. -/
theorem cell2_arrivals :
    iter 138 13021714 = 1 ∧ iter 81 117195425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13021714 ↔ P 117195425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13021714 ≠ iter k 117195425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2825: u = 11 + 2825*16 = 45211, B = 26041618, arrivals 147/166. -/
theorem cell3_arrivals :
    iter 147 26041618 = 1 ∧ iter 166 234374561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26041618 ↔ P 234374561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26041618 ≠ iter k 234374561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2825: u = 19 + 2825*32 = 90419, B = 52081426, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 52081426 = 1 ∧ iter 148 468732833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52081426 ↔ P 468732833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 7423874. -/
theorem cell4_meet : iter 25 52081426 = iter 25 468732833 := by
  decide +kernel
/-- Cell 5 at j = 2825: u = 3 + 2825*64 = 180803, B = 104142610, arrivals 225/225. -/
theorem cell5_arrivals :
    iter 225 104142610 = 1 ∧ iter 225 937283489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104142610 ↔ P 937283489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 17593910. -/
theorem cell5_meet : iter 20 104142610 = iter 20 937283489 := by
  decide +kernel
/-- Cell 6 at j = 2825: u = 99 + 2825*128 = 361699, B = 208338706, arrivals 150/153. -/
theorem cell6_arrivals :
    iter 150 208338706 = 1 ∧ iter 153 1875048353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208338706 ↔ P 1875048353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 208338706 ≠ iter k 1875048353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2825: u = 35 + 2825*256 = 723235, B = 416583442, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 416583442 = 1 ∧ iter 151 3749250977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416583442 ↔ P 3749250977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 62558075. -/
theorem cell7_meet : iter 17 416583442 = iter 17 3749250977 := by
  decide +kernel
/-- Cell 8 at j = 2825: u = 419 + 2825*512 = 1446819, B = 833367826, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 833367826 = 1 ∧ iter 125 7500310433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833367826 ↔ P 7500310433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 46929872. -/
theorem cell8_meet : iter 20 833367826 = iter 20 7500310433 := by
  decide +kernel
/-- Cell 9 at j = 2825: u = 675 + 2825*1024 = 2893475, B = 1666641682, arrivals 229/229. -/
theorem cell9_arrivals :
    iter 229 1666641682 = 1 ∧ iter 229 14999775137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1666641682 ↔ P 14999775137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 46927226. -/
theorem cell9_meet : iter 21 1666641682 = iter 21 14999775137 := by
  decide +kernel
/-- Cell 10 at j = 2825: u = 163 + 2825*2048 = 5785763, B = 3332599570, arrivals 211/154. -/
theorem cell10_arrivals :
    iter 211 3332599570 = 1 ∧ iter 154 29993396129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3332599570 ↔ P 29993396129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3332599570 ≠ iter k 29993396129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2825: u = 1187 + 2825*4096 = 11572387, B = 6665694994, arrivals 128/166. -/
theorem cell11_arrivals :
    iter 128 6665694994 = 1 ∧ iter 166 59991254945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6665694994 ↔ P 59991254945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 6665694994 = iter 165 59991254945 := by
  decide +kernel
/-- Cell 12 at j = 2825: u = 7331 + 2825*8192 = 23149731, B = 13334245138, arrivals 148/129. -/
theorem cell12_arrivals :
    iter 148 13334245138 = 1 ∧ iter 129 120008206241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13334245138 ↔ P 120008206241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13334245138 ≠ iter k 120008206241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2825: u = 3235 + 2825*16384 = 46288035, B = 26661908242, arrivals 111/111. -/
theorem cell13_arrivals :
    iter 111 26661908242 = 1 ∧ iter 111 239957174177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26661908242 ↔ P 239957174177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 16069529. -/
theorem cell13_meet : iter 63 26661908242 = iter 63 239957174177 := by
  decide +kernel
/-- Cell 14 at j = 2825: u = 11427 + 2825*32768 = 92581027, B = 53326671634, arrivals 196/131. -/
theorem cell14_arrivals :
    iter 196 53326671634 = 1 ∧ iter 131 479940044705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53326671634 ↔ P 479940044705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53326671634 ≠ iter k 479940044705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2825: u = 27811 + 2825*131072 = 370306211, B = 213296377618, arrivals 179/236. -/
theorem cell16_arrivals :
    iter 179 213296377618 = 1 ∧ iter 236 1919667398561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213296377618 ↔ P 1919667398561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 213296377618 ≠ iter k 1919667398561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2825: u = 224419 + 2825*262144 = 740781219, B = 426689982226, arrivals 180/294. -/
theorem cell17_arrivals :
    iter 180 426689982226 = 1 ∧ iter 294 3840209840033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426689982226 ↔ P 3840209840033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 293, value 2. -/
theorem cell17_meet : iter 293 426689982226 = iter 293 3840209840033 := by
  decide +kernel
/-- Cell 18 at j = 2825: u = 93347 + 2825*524288 = 1481206947, B = 853175201554, arrivals 154/162. -/
theorem cell18_arrivals :
    iter 154 853175201554 = 1 ∧ iter 162 7678576813985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853175201554 ↔ P 7678576813985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 853175201554 = iter 161 7678576813985 := by
  decide +kernel
/-- Cell 28 at j = 2825: u = 409824419 + 2825*452984832 = 1280091974819, B = 737332977495826, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 737332977495826 = 1 ∧ iter 243 6635996797462433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737332977495826 ↔ P 6635996797462433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 2314590194. -/
theorem cell28_meet : iter 69 737332977495826 = iter 69 6635996797462433 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2825: [0, 2, 3, 6, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3254482 ≠ iter k 29290337 ∧
    iter k 13021714 ≠ iter k 117195425 ∧
    iter k 26041618 ≠ iter k 234374561 ∧
    iter k 208338706 ≠ iter k 1875048353 ∧
    iter k 3332599570 ≠ iter k 29993396129 ∧
    iter k 13334245138 ≠ iter k 120008206241 ∧
    iter k 53326671634 ≠ iter k 479940044705 ∧
    iter k 213296377618 ≠ iter k 1919667398561 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2825
