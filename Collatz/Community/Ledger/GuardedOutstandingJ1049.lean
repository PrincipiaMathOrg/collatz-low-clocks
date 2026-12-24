set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1049.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1049, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1049 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1049.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1049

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










/-- Cell 0 at j = 1049: u = 0 + 1049*2 = 2098, B = 1208530, arrivals 49/79. -/
theorem cell0_arrivals :
    iter 49 1208530 = 1 ∧ iter 79 10876769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208530 ↔ P 10876769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 2. -/
theorem cell0_meet : iter 78 1208530 = iter 78 10876769 := by
  decide +kernel
/-- Cell 1 at j = 1049: u = 1 + 1049*4 = 4197, B = 2417554, arrivals 134/107. -/
theorem cell1_arrivals :
    iter 134 2417554 = 1 ∧ iter 107 21757985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2417554 ↔ P 21757985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2417554 ≠ iter k 21757985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1049: u = 7 + 1049*8 = 8399, B = 4837906, arrivals 89/135. -/
theorem cell2_arrivals :
    iter 89 4837906 = 1 ∧ iter 135 43541153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4837906 ↔ P 43541153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 4837906 = iter 134 43541153 := by
  decide +kernel
/-- Cell 3 at j = 1049: u = 11 + 1049*16 = 16795, B = 9674002, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 9674002 = 1 ∧ iter 163 87066017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9674002 ↔ P 87066017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 7688. -/
theorem cell3_meet : iter 126 9674002 = iter 126 87066017 := by
  decide +kernel
/-- Cell 4 at j = 1049: u = 19 + 1049*32 = 33587, B = 19346194, arrivals 194/99. -/
theorem cell4_arrivals :
    iter 194 19346194 = 1 ∧ iter 99 174115745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19346194 ↔ P 174115745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19346194 ≠ iter k 174115745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1049: u = 3 + 1049*64 = 67139, B = 38672146, arrivals 84/157. -/
theorem cell5_arrivals :
    iter 84 38672146 = 1 ∧ iter 157 348049313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38672146 ↔ P 348049313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38672146 ≠ iter k 348049313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1049: u = 99 + 1049*128 = 134371, B = 77397778, arrivals 85/223. -/
theorem cell6_arrivals :
    iter 85 77397778 = 1 ∧ iter 223 696580001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77397778 ↔ P 696580001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 222, value 2. -/
theorem cell6_meet : iter 222 77397778 = iter 222 696580001 := by
  decide +kernel
/-- Cell 7 at j = 1049: u = 35 + 1049*256 = 268579, B = 154701586, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 154701586 = 1 ∧ iter 86 1392314273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154701586 ↔ P 1392314273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 23231441. -/
theorem cell7_meet : iter 17 154701586 = iter 17 1392314273 := by
  decide +kernel
/-- Cell 8 at j = 1049: u = 419 + 1049*512 = 537507, B = 309604114, arrivals 179/160. -/
theorem cell8_arrivals :
    iter 179 309604114 = 1 ∧ iter 160 2786437025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309604114 ↔ P 2786437025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 309604114 ≠ iter k 2786437025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1049: u = 675 + 1049*1024 = 1074851, B = 619114258, arrivals 169/161. -/
theorem cell9_arrivals :
    iter 169 619114258 = 1 ∧ iter 161 5572028321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619114258 ↔ P 5572028321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 619114258 = iter 168 5572028321 := by
  decide +kernel
/-- Cell 10 at j = 1049: u = 163 + 1049*2048 = 2148515, B = 1237544722, arrivals 89/143. -/
theorem cell10_arrivals :
    iter 89 1237544722 = 1 ∧ iter 143 11137902497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237544722 ↔ P 11137902497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 1237544722 = iter 142 11137902497 := by
  decide +kernel
/-- Cell 11 at j = 1049: u = 1187 + 1049*4096 = 4297891, B = 2475585298, arrivals 228/90. -/
theorem cell11_arrivals :
    iter 228 2475585298 = 1 ∧ iter 90 22280267681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2475585298 ↔ P 22280267681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 2475585298 = iter 227 22280267681 := by
  decide +kernel
/-- Cell 12 at j = 1049: u = 7331 + 1049*8192 = 8600739, B = 4954025746, arrivals 145/164. -/
theorem cell12_arrivals :
    iter 145 4954025746 = 1 ∧ iter 164 44586231713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4954025746 ↔ P 44586231713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4954025746 ≠ iter k 44586231713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1049: u = 3235 + 1049*16384 = 17190051, B = 9901469458, arrivals 92/165. -/
theorem cell13_arrivals :
    iter 92 9901469458 = 1 ∧ iter 165 89113225121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9901469458 ↔ P 89113225121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9901469458 ≠ iter k 89113225121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1049: u = 11427 + 1049*32768 = 34385059, B = 19805794066, arrivals 231/174. -/
theorem cell14_arrivals :
    iter 231 19805794066 = 1 ∧ iter 174 178252146593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19805794066 ↔ P 178252146593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19805794066 ≠ iter k 178252146593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1049: u = 27811 + 1049*131072 = 137522339, B = 79212867346, arrivals 244/206. -/
theorem cell16_arrivals :
    iter 244 79212867346 = 1 ∧ iter 206 712915806113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79212867346 ↔ P 712915806113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 79212867346 = iter 243 712915806113 := by
  decide +kernel
/-- Cell 17 at j = 1049: u = 224419 + 1049*262144 = 275213475, B = 158522961682, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 158522961682 = 1 ∧ iter 188 1426706655137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158522961682 ↔ P 1426706655137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 81, value 2391302. -/
theorem cell17_meet : iter 81 158522961682 = iter 81 1426706655137 := by
  decide +kernel
/-- Cell 18 at j = 1049: u = 93347 + 1049*524288 = 550071459, B = 316841160466, arrivals 216/170. -/
theorem cell18_arrivals :
    iter 216 316841160466 = 1 ∧ iter 170 2851570444193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316841160466 ↔ P 2851570444193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 316841160466 = iter 215 2851570444193 := by
  decide +kernel
/-- Cell 28 at j = 1049: u = 409824419 + 1049*452984832 = 475590913187, B = 273940365995794, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 273940365995794 = 1 ∧ iter 251 2465463293962145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273940365995794 ↔ P 2465463293962145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 57199865627. -/
theorem cell28_meet : iter 36 273940365995794 = iter 36 2465463293962145 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1049: [1, 4, 5, 8, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2417554 ≠ iter k 21757985 ∧
    iter k 19346194 ≠ iter k 174115745 ∧
    iter k 38672146 ≠ iter k 348049313 ∧
    iter k 309604114 ≠ iter k 2786437025 ∧
    iter k 4954025746 ≠ iter k 44586231713 ∧
    iter k 9901469458 ≠ iter k 89113225121 ∧
    iter k 19805794066 ≠ iter k 178252146593 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1049
