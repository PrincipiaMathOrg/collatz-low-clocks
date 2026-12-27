set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2894.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2894, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2894 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2894.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2894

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










/-- Cell 0 at j = 2894: u = 0 + 2894*2 = 5788, B = 3333970, arrivals 109/82. -/
theorem cell0_arrivals :
    iter 109 3333970 = 1 ∧ iter 82 30005729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3333970 ↔ P 30005729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3333970 ≠ iter k 30005729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2894: u = 1 + 2894*4 = 11577, B = 6668434, arrivals 183/94. -/
theorem cell1_arrivals :
    iter 183 6668434 = 1 ∧ iter 94 60015905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6668434 ↔ P 60015905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6668434 ≠ iter k 60015905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2894: u = 7 + 2894*8 = 23159, B = 13339666, arrivals 127/149. -/
theorem cell2_arrivals :
    iter 127 13339666 = 1 ∧ iter 149 120056993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13339666 ↔ P 120056993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 13339666 = iter 148 120056993 := by
  decide +kernel
/-- Cell 3 at j = 2894: u = 11 + 2894*16 = 46315, B = 26677522, arrivals 147/185. -/
theorem cell3_arrivals :
    iter 147 26677522 = 1 ∧ iter 185 240097697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26677522 ↔ P 240097697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 26677522 = iter 184 240097697 := by
  decide +kernel
/-- Cell 4 at j = 2894: u = 19 + 2894*32 = 92627, B = 53353234, arrivals 186/186. -/
theorem cell4_arrivals :
    iter 186 53353234 = 1 ∧ iter 186 480179105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53353234 ↔ P 480179105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 86, value 6113. -/
theorem cell4_meet : iter 86 53353234 = iter 86 480179105 := by
  decide +kernel
/-- Cell 5 at j = 2894: u = 3 + 2894*64 = 185219, B = 106686226, arrivals 87/149. -/
theorem cell5_arrivals :
    iter 87 106686226 = 1 ∧ iter 149 960176033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106686226 ↔ P 960176033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 106686226 = iter 148 960176033 := by
  decide +kernel
/-- Cell 6 at j = 2894: u = 99 + 2894*128 = 370531, B = 213425938, arrivals 99/115. -/
theorem cell6_arrivals :
    iter 99 213425938 = 1 ∧ iter 115 1920833441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213425938 ↔ P 1920833441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 213425938 = iter 114 1920833441 := by
  decide +kernel
/-- Cell 7 at j = 2894: u = 35 + 2894*256 = 740899, B = 426757906, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 426757906 = 1 ∧ iter 189 3840821153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426757906 ↔ P 3840821153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 6008060. -/
theorem cell7_meet : iter 22 426757906 = iter 22 3840821153 := by
  decide +kernel
/-- Cell 8 at j = 2894: u = 419 + 2894*512 = 1482147, B = 853716754, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 853716754 = 1 ∧ iter 117 7683450785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853716754 ↔ P 7683450785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 96151583. -/
theorem cell8_meet : iter 19 853716754 = iter 19 7683450785 := by
  decide +kernel
/-- Cell 9 at j = 2894: u = 675 + 2894*1024 = 2964131, B = 1707339538, arrivals 118/237. -/
theorem cell9_arrivals :
    iter 118 1707339538 = 1 ∧ iter 237 15366055841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1707339538 ↔ P 15366055841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1707339538 ≠ iter k 15366055841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2894: u = 163 + 2894*2048 = 5927075, B = 3413995282, arrivals 146/379. -/
theorem cell10_arrivals :
    iter 146 3413995282 = 1 ∧ iter 379 30725957537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3413995282 ↔ P 30725957537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3413995282 ≠ iter k 30725957537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2894: u = 1187 + 2894*4096 = 11855011, B = 6828486418, arrivals 155/193. -/
theorem cell11_arrivals :
    iter 155 6828486418 = 1 ∧ iter 193 61456377761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6828486418 ↔ P 61456377761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6828486418 = iter 192 61456377761 := by
  decide +kernel
/-- Cell 12 at j = 2894: u = 7331 + 2894*8192 = 23714979, B = 13659827986, arrivals 137/137. -/
theorem cell12_arrivals :
    iter 137 13659827986 = 1 ∧ iter 137 122938451873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13659827986 ↔ P 122938451873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 41, value 802190. -/
theorem cell12_meet : iter 41 13659827986 = iter 41 122938451873 := by
  decide +kernel
/-- Cell 13 at j = 2894: u = 3235 + 2894*16384 = 47418531, B = 27313073938, arrivals 195/157. -/
theorem cell13_arrivals :
    iter 195 27313073938 = 1 ∧ iter 157 245817665441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27313073938 ↔ P 245817665441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 27313073938 = iter 194 245817665441 := by
  decide +kernel
/-- Cell 14 at j = 2894: u = 11427 + 2894*32768 = 94842019, B = 54629003026, arrivals 196/223. -/
theorem cell14_arrivals :
    iter 196 54629003026 = 1 ∧ iter 223 491661027233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54629003026 ↔ P 491661027233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54629003026 ≠ iter k 491661027233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2894: u = 27811 + 2894*131072 = 379350179, B = 218505703186, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 218505703186 = 1 ∧ iter 179 1966551328673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218505703186 ↔ P 1966551328673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 312169646. -/
theorem cell16_meet : iter 57 218505703186 = iter 57 1966551328673 := by
  decide +kernel
/-- Cell 17 at j = 2894: u = 224419 + 2894*262144 = 758869155, B = 437108633362, arrivals 110/126. -/
theorem cell17_arrivals :
    iter 110 437108633362 = 1 ∧ iter 126 3933977700257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437108633362 ↔ P 3933977700257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 125, value 2. -/
theorem cell17_meet : iter 125 437108633362 = iter 125 3933977700257 := by
  decide +kernel
/-- Cell 18 at j = 2894: u = 93347 + 2894*524288 = 1517382819, B = 874012503826, arrivals 127/200. -/
theorem cell18_arrivals :
    iter 127 874012503826 = 1 ∧ iter 200 7866112534433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874012503826 ↔ P 7866112534433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 874012503826 ≠ iter k 7866112534433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2894: u = 409824419 + 2894*452984832 = 1311347928227, B = 755336406658834, arrivals 170/270. -/
theorem cell28_arrivals :
    iter 170 755336406658834 = 1 ∧ iter 270 6798027659929505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755336406658834 ↔ P 6798027659929505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 755336406658834 = iter 269 6798027659929505 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2894: [0, 1, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3333970 ≠ iter k 30005729 ∧
    iter k 6668434 ≠ iter k 60015905 ∧
    iter k 1707339538 ≠ iter k 15366055841 ∧
    iter k 3413995282 ≠ iter k 30725957537 ∧
    iter k 54629003026 ≠ iter k 491661027233 ∧
    iter k 874012503826 ≠ iter k 7866112534433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2894
