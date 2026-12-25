set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 628.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 628, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 628 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 628.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ628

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










/-- Cell 0 at j = 628: u = 0 + 628*2 = 1256, B = 723538, arrivals 118/145. -/
theorem cell0_arrivals :
    iter 118 723538 = 1 ∧ iter 145 6511841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723538 ↔ P 6511841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 723538 ≠ iter k 6511841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 628: u = 1 + 628*4 = 2513, B = 1447570, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 1447570 = 1 ∧ iter 73 13028129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1447570 ↔ P 13028129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 1640. -/
theorem cell1_meet : iter 51 1447570 = iter 51 13028129 := by
  decide +kernel
/-- Cell 2 at j = 628: u = 7 + 628*8 = 5031, B = 2897938, arrivals 158/120. -/
theorem cell2_arrivals :
    iter 158 2897938 = 1 ∧ iter 120 26081441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2897938 ↔ P 26081441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 157, value 2. -/
theorem cell2_meet : iter 157 2897938 = iter 157 26081441 := by
  decide +kernel
/-- Cell 3 at j = 628: u = 11 + 628*16 = 10059, B = 5794066, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 5794066 = 1 ∧ iter 132 52146593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5794066 ↔ P 52146593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1858292. -/
theorem cell3_meet : iter 27 5794066 = iter 27 52146593 := by
  decide +kernel
/-- Cell 4 at j = 628: u = 19 + 628*32 = 20115, B = 11586322, arrivals 52/84. -/
theorem cell4_arrivals :
    iter 52 11586322 = 1 ∧ iter 84 104276897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11586322 ↔ P 104276897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 2. -/
theorem cell4_meet : iter 83 11586322 = iter 83 104276897 := by
  decide +kernel
/-- Cell 5 at j = 628: u = 3 + 628*64 = 40195, B = 23152402, arrivals 180/142. -/
theorem cell5_arrivals :
    iter 180 23152402 = 1 ∧ iter 142 208371617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23152402 ↔ P 208371617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 23152402 = iter 179 208371617 := by
  decide +kernel
/-- Cell 6 at j = 628: u = 99 + 628*128 = 80483, B = 46358290, arrivals 135/86. -/
theorem cell6_arrivals :
    iter 135 46358290 = 1 ∧ iter 86 417224609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46358290 ↔ P 417224609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 46358290 ≠ iter k 417224609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 628: u = 35 + 628*256 = 160803, B = 92622610, arrivals 55/55. -/
theorem cell7_arrivals :
    iter 55 92622610 = 1 ∧ iter 55 833603489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92622610 ↔ P 833603489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9272720. -/
theorem cell7_meet : iter 16 92622610 = iter 16 833603489 := by
  decide +kernel
/-- Cell 8 at j = 628: u = 419 + 628*512 = 321955, B = 185446162, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 185446162 = 1 ∧ iter 164 1669015457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185446162 ↔ P 1669015457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 99353. -/
theorem cell8_meet : iter 60 185446162 = iter 60 1669015457 := by
  decide +kernel
/-- Cell 9 at j = 628: u = 675 + 628*1024 = 643747, B = 370798354, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 370798354 = 1 ∧ iter 138 3337185185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370798354 ↔ P 3337185185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 1488224. -/
theorem cell9_meet : iter 46 370798354 = iter 46 3337185185 := by
  decide +kernel
/-- Cell 10 at j = 628: u = 163 + 628*2048 = 1286307, B = 740912914, arrivals 155/155. -/
theorem cell10_arrivals :
    iter 155 740912914 = 1 ∧ iter 155 6668216225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740912914 ↔ P 6668216225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 67, value 27911. -/
theorem cell10_meet : iter 67 740912914 = iter 67 6668216225 := by
  decide +kernel
/-- Cell 11 at j = 628: u = 1187 + 628*4096 = 2573475, B = 1482321682, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 1482321682 = 1 ∧ iter 167 13340895137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1482321682 ↔ P 13340895137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 15651515. -/
theorem cell11_meet : iter 24 1482321682 = iter 24 13340895137 := by
  decide +kernel
/-- Cell 12 at j = 628: u = 7331 + 628*8192 = 5151907, B = 2967498514, arrivals 111/157. -/
theorem cell12_arrivals :
    iter 111 2967498514 = 1 ∧ iter 157 26707486625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2967498514 ↔ P 26707486625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 2967498514 = iter 156 26707486625 := by
  decide +kernel
/-- Cell 13 at j = 628: u = 3235 + 628*16384 = 10292387, B = 5928414994, arrivals 131/161. -/
theorem cell13_arrivals :
    iter 131 5928414994 = 1 ∧ iter 161 53355734945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5928414994 ↔ P 53355734945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 5928414994 = iter 160 53355734945 := by
  decide +kernel
/-- Cell 14 at j = 628: u = 11427 + 628*32768 = 20589731, B = 11859685138, arrivals 132/162. -/
theorem cell14_arrivals :
    iter 132 11859685138 = 1 ∧ iter 162 106737166241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11859685138 ↔ P 106737166241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 161, value 2. -/
theorem cell14_meet : iter 161 11859685138 = iter 161 106737166241 := by
  decide +kernel
/-- Cell 16 at j = 628: u = 27811 + 628*131072 = 82341027, B = 47428431634, arrivals 96/118. -/
theorem cell16_arrivals :
    iter 96 47428431634 = 1 ∧ iter 118 426855884705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47428431634 ↔ P 426855884705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 2. -/
theorem cell16_meet : iter 117 47428431634 = iter 117 426855884705 := by
  decide +kernel
/-- Cell 17 at j = 628: u = 224419 + 628*262144 = 164850851, B = 94954090258, arrivals 97/184. -/
theorem cell17_arrivals :
    iter 97 94954090258 = 1 ∧ iter 184 854586812321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94954090258 ↔ P 854586812321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 94954090258 ≠ iter k 854586812321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 628: u = 93347 + 628*524288 = 329346211, B = 189703417618, arrivals 185/193. -/
theorem cell18_arrivals :
    iter 185 189703417618 = 1 ∧ iter 193 1707330758561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189703417618 ↔ P 1707330758561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 189703417618 = iter 192 1707330758561 := by
  decide +kernel
/-- Cell 28 at j = 628: u = 409824419 + 628*452984832 = 284884298915, B = 164093356175122, arrivals 187/252. -/
theorem cell28_arrivals :
    iter 187 164093356175122 = 1 ∧ iter 252 1476840205576097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164093356175122 ↔ P 1476840205576097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 164093356175122 ≠ iter k 1476840205576097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 628: [0, 6, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 723538 ≠ iter k 6511841 ∧
    iter k 46358290 ≠ iter k 417224609 ∧
    iter k 94954090258 ≠ iter k 854586812321 ∧
    iter k 164093356175122 ≠ iter k 1476840205576097 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ628
