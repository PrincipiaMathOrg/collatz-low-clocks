set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3985.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3985, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3985 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3985.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3985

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










/-- Cell 0 at j = 3985: u = 0 + 3985*2 = 7970, B = 4590802, arrivals 73/211. -/
theorem cell0_arrivals :
    iter 73 4590802 = 1 ∧ iter 211 41317217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4590802 ↔ P 41317217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 4590802 = iter 210 41317217 := by
  decide +kernel
/-- Cell 1 at j = 3985: u = 1 + 3985*4 = 15941, B = 9182098, arrivals 147/90. -/
theorem cell1_arrivals :
    iter 147 9182098 = 1 ∧ iter 90 82638881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9182098 ↔ P 82638881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9182098 ≠ iter k 82638881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3985: u = 7 + 3985*8 = 31887, B = 18366994, arrivals 148/75. -/
theorem cell2_arrivals :
    iter 148 18366994 = 1 ∧ iter 75 165302945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18366994 ↔ P 165302945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18366994 ≠ iter k 165302945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3985: u = 11 + 3985*16 = 63771, B = 36732178, arrivals 149/92. -/
theorem cell3_arrivals :
    iter 149 36732178 = 1 ∧ iter 92 330589601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36732178 ↔ P 330589601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36732178 ≠ iter k 330589601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3985: u = 19 + 3985*32 = 127539, B = 73462546, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 73462546 = 1 ∧ iter 150 661162913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73462546 ↔ P 661162913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 5327. -/
theorem cell4_meet : iter 93 73462546 = iter 93 661162913 := by
  decide +kernel
/-- Cell 5 at j = 3985: u = 3 + 3985*64 = 255043, B = 146904850, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 146904850 = 1 ∧ iter 159 1322143649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146904850 ↔ P 1322143649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 138035. -/
theorem cell5_meet : iter 37 146904850 = iter 37 1322143649 := by
  decide +kernel
/-- Cell 6 at j = 3985: u = 99 + 3985*128 = 510179, B = 293863186, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 293863186 = 1 ∧ iter 95 2644768673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293863186 ↔ P 2644768673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 24822704. -/
theorem cell6_meet : iter 21 293863186 = iter 21 2644768673 := by
  decide +kernel
/-- Cell 7 at j = 3985: u = 35 + 3985*256 = 1020195, B = 587632402, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 587632402 = 1 ∧ iter 134 5288691617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587632402 ↔ P 5288691617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 88244390. -/
theorem cell7_meet : iter 17 587632402 = iter 17 5288691617 := by
  decide +kernel
/-- Cell 8 at j = 3985: u = 419 + 3985*512 = 2040739, B = 1175465746, arrivals 173/154. -/
theorem cell8_arrivals :
    iter 173 1175465746 = 1 ∧ iter 154 10579191713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175465746 ↔ P 10579191713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1175465746 ≠ iter k 10579191713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3985: u = 675 + 3985*1024 = 4081315, B = 2350837522, arrivals 166/155. -/
theorem cell9_arrivals :
    iter 166 2350837522 = 1 ∧ iter 155 21157537697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2350837522 ↔ P 21157537697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2350837522 ≠ iter k 21157537697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3985: u = 163 + 3985*2048 = 8161443, B = 4700991250, arrivals 83/164. -/
theorem cell10_arrivals :
    iter 83 4700991250 = 1 ∧ iter 164 42308921249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4700991250 ↔ P 42308921249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4700991250 ≠ iter k 42308921249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3985: u = 1187 + 3985*4096 = 16323747, B = 9402478354, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9402478354 = 1 ∧ iter 157 84622305185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9402478354 ↔ P 84622305185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 251299307. -/
theorem cell11_meet : iter 29 9402478354 = iter 29 84622305185 := by
  decide +kernel
/-- Cell 12 at j = 3985: u = 7331 + 3985*8192 = 32652451, B = 18807811858, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 18807811858 = 1 ∧ iter 150 169270306721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18807811858 ↔ P 169270306721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 239384. -/
theorem cell12_meet : iter 86 18807811858 = iter 86 169270306721 := by
  decide +kernel
/-- Cell 13 at j = 3985: u = 3235 + 3985*16384 = 65293475, B = 37609041682, arrivals 167/140. -/
theorem cell13_arrivals :
    iter 167 37609041682 = 1 ∧ iter 140 338481375137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37609041682 ↔ P 338481375137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37609041682 ≠ iter k 338481375137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3985: u = 11427 + 3985*32768 = 130591907, B = 75220938514, arrivals 106/206. -/
theorem cell14_arrivals :
    iter 106 75220938514 = 1 ∧ iter 206 676988446625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75220938514 ↔ P 676988446625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 75220938514 = iter 205 676988446625 := by
  decide +kernel
/-- Cell 16 at j = 3985: u = 27811 + 3985*131072 = 522349731, B = 300873445138, arrivals 227/227. -/
theorem cell16_arrivals :
    iter 227 300873445138 = 1 ∧ iter 227 2707861006241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300873445138 ↔ P 2707861006241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 99, value 1022348. -/
theorem cell16_meet : iter 99 300873445138 = iter 99 2707861006241 := by
  decide +kernel
/-- Cell 17 at j = 3985: u = 224419 + 3985*262144 = 1044868259, B = 601844117266, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 601844117266 = 1 ∧ iter 182 5416597055393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601844117266 ↔ P 5416597055393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 81, value 3026261. -/
theorem cell17_meet : iter 81 601844117266 = iter 81 5416597055393 := by
  decide +kernel
/-- Cell 18 at j = 3985: u = 93347 + 3985*524288 = 2089381027, B = 1203483471634, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 1203483471634 = 1 ∧ iter 183 10831351244705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203483471634 ↔ P 10831351244705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 71640200. -/
theorem cell18_meet : iter 60 1203483471634 = iter 60 10831351244705 := by
  decide +kernel
/-- Cell 28 at j = 3985: u = 409824419 + 3985*452984832 = 1805554379939, B = 1039999322844946, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1039999322844946 = 1 ∧ iter 177 9359993905604513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039999322844946 ↔ P 9359993905604513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 183225459395. -/
theorem cell28_meet : iter 41 1039999322844946 = iter 41 9359993905604513 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3985: [1, 2, 3, 8, 9, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9182098 ≠ iter k 82638881 ∧
    iter k 18366994 ≠ iter k 165302945 ∧
    iter k 36732178 ≠ iter k 330589601 ∧
    iter k 1175465746 ≠ iter k 10579191713 ∧
    iter k 2350837522 ≠ iter k 21157537697 ∧
    iter k 4700991250 ≠ iter k 42308921249 ∧
    iter k 37609041682 ≠ iter k 338481375137 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3985
