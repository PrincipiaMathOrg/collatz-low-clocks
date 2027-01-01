set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1865.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1865, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1865 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1865.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1865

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










/-- Cell 0 at j = 1865: u = 0 + 1865*2 = 3730, B = 2148562, arrivals 83/102. -/
theorem cell0_arrivals :
    iter 83 2148562 = 1 ∧ iter 102 19337057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2148562 ↔ P 19337057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2148562 ≠ iter k 19337057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1865: u = 1 + 1865*4 = 7461, B = 4297618, arrivals 81/138. -/
theorem cell1_arrivals :
    iter 81 4297618 = 1 ∧ iter 138 38678561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4297618 ↔ P 38678561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4297618 ≠ iter k 38678561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1865: u = 7 + 1865*8 = 14927, B = 8598034, arrivals 166/223. -/
theorem cell2_arrivals :
    iter 166 8598034 = 1 ∧ iter 223 77382305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8598034 ↔ P 77382305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8598034 ≠ iter k 77382305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1865: u = 11 + 1865*16 = 29851, B = 17194258, arrivals 140/83. -/
theorem cell3_arrivals :
    iter 140 17194258 = 1 ∧ iter 83 154748321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17194258 ↔ P 154748321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17194258 ≠ iter k 154748321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1865: u = 19 + 1865*32 = 59699, B = 34386706, arrivals 160/160. -/
theorem cell4_arrivals :
    iter 160 34386706 = 1 ∧ iter 160 309480353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34386706 ↔ P 309480353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 1378577. -/
theorem cell4_meet : iter 30 34386706 = iter 30 309480353 := by
  decide +kernel
/-- Cell 5 at j = 1865: u = 3 + 1865*64 = 119363, B = 68753170, arrivals 245/96. -/
theorem cell5_arrivals :
    iter 245 68753170 = 1 ∧ iter 96 618778529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68753170 ↔ P 618778529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68753170 ≠ iter k 618778529 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1865: u = 99 + 1865*128 = 238819, B = 137559826, arrivals 181/181. -/
theorem cell6_arrivals :
    iter 181 137559826 = 1 ∧ iter 181 1238038433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137559826 ↔ P 1238038433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 23239433. -/
theorem cell6_meet : iter 20 137559826 = iter 20 1238038433 := by
  decide +kernel
/-- Cell 7 at j = 1865: u = 35 + 1865*256 = 477475, B = 275025682, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 275025682 = 1 ∧ iter 109 2475231137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275025682 ↔ P 2475231137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 41300435. -/
theorem cell7_meet : iter 17 275025682 = iter 17 2475231137 := by
  decide +kernel
/-- Cell 8 at j = 1865: u = 419 + 1865*512 = 955299, B = 550252306, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 550252306 = 1 ∧ iter 91 4952270753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550252306 ↔ P 4952270753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 30986642. -/
theorem cell8_meet : iter 20 550252306 = iter 20 4952270753 := by
  decide +kernel
/-- Cell 9 at j = 1865: u = 675 + 1865*1024 = 1910435, B = 1100410642, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 1100410642 = 1 ∧ iter 165 9903695777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100410642 ↔ P 9903695777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 30983996. -/
theorem cell9_meet : iter 21 1100410642 = iter 21 9903695777 := by
  decide +kernel
/-- Cell 10 at j = 1865: u = 163 + 1865*2048 = 3819683, B = 2200137490, arrivals 174/112. -/
theorem cell10_arrivals :
    iter 174 2200137490 = 1 ∧ iter 112 19801237409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2200137490 ↔ P 19801237409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2200137490 = iter 173 19801237409 := by
  decide +kernel
/-- Cell 11 at j = 1865: u = 1187 + 1865*4096 = 7640227, B = 4400770834, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 4400770834 = 1 ∧ iter 148 39606937505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4400770834 ↔ P 39606937505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 19406. -/
theorem cell11_meet : iter 59 4400770834 = iter 59 39606937505 := by
  decide +kernel
/-- Cell 12 at j = 1865: u = 7331 + 1865*8192 = 15285411, B = 8804396818, arrivals 233/168. -/
theorem cell12_arrivals :
    iter 233 8804396818 = 1 ∧ iter 168 79239571361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8804396818 ↔ P 79239571361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8804396818 ≠ iter k 79239571361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1865: u = 3235 + 1865*16384 = 30559395, B = 17602211602, arrivals 177/215. -/
theorem cell13_arrivals :
    iter 177 17602211602 = 1 ∧ iter 215 158419904417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17602211602 ↔ P 158419904417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 17602211602 = iter 214 158419904417 := by
  decide +kernel
/-- Cell 14 at j = 1865: u = 11427 + 1865*32768 = 61123747, B = 35207278354, arrivals 170/208. -/
theorem cell14_arrivals :
    iter 170 35207278354 = 1 ∧ iter 208 316865505185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35207278354 ↔ P 316865505185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 35207278354 = iter 207 316865505185 := by
  decide +kernel
/-- Cell 16 at j = 1865: u = 27811 + 1865*131072 = 244477091, B = 140818804498, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 140818804498 = 1 ∧ iter 115 1267369240481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140818804498 ↔ P 1267369240481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 91, value 692. -/
theorem cell16_meet : iter 91 140818804498 = iter 91 1267369240481 := by
  decide +kernel
/-- Cell 17 at j = 1865: u = 224419 + 1865*262144 = 489122979, B = 281734835986, arrivals 119/181. -/
theorem cell17_arrivals :
    iter 119 281734835986 = 1 ∧ iter 181 2535613523873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281734835986 ↔ P 2535613523873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 281734835986 = iter 180 2535613523873 := by
  decide +kernel
/-- Cell 18 at j = 1865: u = 93347 + 1865*524288 = 977890467, B = 563264909074, arrivals 155/155. -/
theorem cell18_arrivals :
    iter 155 563264909074 = 1 ∧ iter 155 5069384181665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563264909074 ↔ P 5069384181665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 137, value 101. -/
theorem cell18_meet : iter 137 563264909074 = iter 137 5069384181665 := by
  decide +kernel
/-- Cell 28 at j = 1865: u = 409824419 + 1865*452984832 = 845226536099, B = 486850484793106, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 486850484793106 = 1 ∧ iter 206 4381654363137953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486850484793106 ↔ P 4381654363137953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 514635356621. -/
theorem cell28_meet : iter 40 486850484793106 = iter 40 4381654363137953 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1865: [0, 1, 2, 3, 5, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2148562 ≠ iter k 19337057 ∧
    iter k 4297618 ≠ iter k 38678561 ∧
    iter k 8598034 ≠ iter k 77382305 ∧
    iter k 17194258 ≠ iter k 154748321 ∧
    iter k 68753170 ≠ iter k 618778529 ∧
    iter k 8804396818 ≠ iter k 79239571361 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1865
