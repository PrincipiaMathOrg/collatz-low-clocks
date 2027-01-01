set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3113.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3113, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3113 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3113.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3113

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










/-- Cell 0 at j = 3113: u = 0 + 3113*2 = 6226, B = 3586258, arrivals 87/125. -/
theorem cell0_arrivals :
    iter 87 3586258 = 1 ∧ iter 125 32276321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3586258 ↔ P 32276321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3586258 = iter 124 32276321 := by
  decide +kernel
/-- Cell 1 at j = 3113: u = 1 + 3113*4 = 12453, B = 7173010, arrivals 96/148. -/
theorem cell1_arrivals :
    iter 96 7173010 = 1 ∧ iter 148 64557089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7173010 ↔ P 64557089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 7173010 = iter 147 64557089 := by
  decide +kernel
/-- Cell 2 at j = 3113: u = 7 + 3113*8 = 24911, B = 14348818, arrivals 70/97. -/
theorem cell2_arrivals :
    iter 70 14348818 = 1 ∧ iter 97 129139361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14348818 ↔ P 129139361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14348818 ≠ iter k 129139361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3113: u = 11 + 3113*16 = 49819, B = 28695826, arrivals 101/155. -/
theorem cell3_arrivals :
    iter 101 28695826 = 1 ∧ iter 155 258262433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28695826 ↔ P 258262433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 28695826 = iter 154 258262433 := by
  decide +kernel
/-- Cell 4 at j = 3113: u = 19 + 3113*32 = 99635, B = 57389842, arrivals 102/129. -/
theorem cell4_arrivals :
    iter 102 57389842 = 1 ∧ iter 129 516508577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57389842 ↔ P 516508577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57389842 ≠ iter k 516508577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3113: u = 3 + 3113*64 = 199235, B = 114759442, arrivals 157/138. -/
theorem cell5_arrivals :
    iter 157 114759442 = 1 ∧ iter 138 1032834977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114759442 ↔ P 1032834977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114759442 ≠ iter k 1032834977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3113: u = 99 + 3113*128 = 398563, B = 229572370, arrivals 150/158. -/
theorem cell6_arrivals :
    iter 150 229572370 = 1 ∧ iter 158 2066151329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229572370 ↔ P 2066151329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 229572370 = iter 157 2066151329 := by
  decide +kernel
/-- Cell 7 at j = 3113: u = 35 + 3113*256 = 796963, B = 459050770, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 459050770 = 1 ∧ iter 154 4131456929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459050770 ↔ P 4131456929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 68935367. -/
theorem cell7_meet : iter 17 459050770 = iter 17 4131456929 := by
  decide +kernel
/-- Cell 8 at j = 3113: u = 419 + 3113*512 = 1594275, B = 918302482, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 918302482 = 1 ∧ iter 103 8264722337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918302482 ↔ P 8264722337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 51712841. -/
theorem cell8_meet : iter 20 918302482 = iter 20 8264722337 := by
  decide +kernel
/-- Cell 9 at j = 3113: u = 675 + 3113*1024 = 3188387, B = 1836510994, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1836510994 = 1 ∧ iter 153 16528598945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1836510994 ↔ P 16528598945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 51710195. -/
theorem cell9_meet : iter 21 1836510994 = iter 21 16528598945 := by
  decide +kernel
/-- Cell 10 at j = 3113: u = 163 + 3113*2048 = 6375587, B = 3672338194, arrivals 135/181. -/
theorem cell10_arrivals :
    iter 135 3672338194 = 1 ∧ iter 181 33051043745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3672338194 ↔ P 33051043745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3672338194 = iter 180 33051043745 := by
  decide +kernel
/-- Cell 11 at j = 3113: u = 1187 + 3113*4096 = 12752035, B = 7345172242, arrivals 247/174. -/
theorem cell11_arrivals :
    iter 247 7345172242 = 1 ∧ iter 174 66106550177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7345172242 ↔ P 66106550177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7345172242 ≠ iter k 66106550177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3113: u = 7331 + 3113*8192 = 25509027, B = 14693199634, arrivals 107/156. -/
theorem cell12_arrivals :
    iter 107 14693199634 = 1 ∧ iter 156 132238796705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14693199634 ↔ P 132238796705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14693199634 ≠ iter k 132238796705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3113: u = 3235 + 3113*16384 = 51006627, B = 29379817234, arrivals 249/230. -/
theorem cell13_arrivals :
    iter 249 29379817234 = 1 ∧ iter 230 264418355105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29379817234 ↔ P 264418355105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29379817234 ≠ iter k 264418355105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3113: u = 11427 + 3113*32768 = 102018211, B = 58762489618, arrivals 307/185. -/
theorem cell14_arrivals :
    iter 307 58762489618 = 1 ∧ iter 185 528862406561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58762489618 ↔ P 528862406561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 306, value 2. -/
theorem cell14_meet : iter 306 58762489618 = iter 306 528862406561 := by
  decide +kernel
/-- Cell 16 at j = 3113: u = 27811 + 3113*131072 = 408054947, B = 235039649554, arrivals 111/149. -/
theorem cell16_arrivals :
    iter 111 235039649554 = 1 ∧ iter 149 2115356845985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235039649554 ↔ P 2115356845985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 235039649554 = iter 148 2115356845985 := by
  decide +kernel
/-- Cell 17 at j = 3113: u = 224419 + 3113*262144 = 816278691, B = 470176526098, arrivals 142/115. -/
theorem cell17_arrivals :
    iter 142 470176526098 = 1 ∧ iter 115 4231588734881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470176526098 ↔ P 4231588734881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 470176526098 ≠ iter k 4231588734881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3113: u = 93347 + 3113*524288 = 1632201891, B = 940148289298, arrivals 105/170. -/
theorem cell18_arrivals :
    iter 105 940148289298 = 1 ∧ iter 170 8461334603681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940148289298 ↔ P 8461334603681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 940148289298 ≠ iter k 8461334603681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3113: u = 409824419 + 3113*452984832 = 1410551606435, B = 812477725306642, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 812477725306642 = 1 ∧ iter 297 7312299527759777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812477725306642 ↔ P 7312299527759777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 254472993839. -/
theorem cell28_meet : iter 37 812477725306642 = iter 37 7312299527759777 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3113: [2, 4, 5, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14348818 ≠ iter k 129139361 ∧
    iter k 57389842 ≠ iter k 516508577 ∧
    iter k 114759442 ≠ iter k 1032834977 ∧
    iter k 7345172242 ≠ iter k 66106550177 ∧
    iter k 14693199634 ≠ iter k 132238796705 ∧
    iter k 29379817234 ≠ iter k 264418355105 ∧
    iter k 470176526098 ≠ iter k 4231588734881 ∧
    iter k 940148289298 ≠ iter k 8461334603681 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3113
