set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 987.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 987, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 987 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 987.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ987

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










/-- Cell 0 at j = 987: u = 0 + 987*2 = 1974, B = 1137106, arrivals 60/117. -/
theorem cell0_arrivals :
    iter 60 1137106 = 1 ∧ iter 117 10233953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137106 ↔ P 10233953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1137106 ≠ iter k 10233953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 987: u = 1 + 987*4 = 3949, B = 2274706, arrivals 61/164. -/
theorem cell1_arrivals :
    iter 61 2274706 = 1 ∧ iter 164 20472353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2274706 ↔ P 20472353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2274706 ≠ iter k 20472353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 987: u = 7 + 987*8 = 7903, B = 4552210, arrivals 138/157. -/
theorem cell2_arrivals :
    iter 138 4552210 = 1 ∧ iter 157 40969889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4552210 ↔ P 40969889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4552210 ≠ iter k 40969889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 987: u = 11 + 987*16 = 15803, B = 9102610, arrivals 90/231. -/
theorem cell3_arrivals :
    iter 90 9102610 = 1 ∧ iter 231 81923489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9102610 ↔ P 81923489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9102610 ≠ iter k 81923489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 987: u = 19 + 987*32 = 31603, B = 18203410, arrivals 59/167. -/
theorem cell4_arrivals :
    iter 59 18203410 = 1 ∧ iter 167 163830689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18203410 ↔ P 163830689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 18203410 = iter 166 163830689 := by
  decide +kernel
/-- Cell 5 at j = 987: u = 3 + 987*64 = 63171, B = 36386578, arrivals 130/144. -/
theorem cell5_arrivals :
    iter 130 36386578 = 1 ∧ iter 144 327479201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36386578 ↔ P 327479201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 36386578 = iter 143 327479201 := by
  decide +kernel
/-- Cell 6 at j = 987: u = 99 + 987*128 = 126435, B = 72826642, arrivals 142/93. -/
theorem cell6_arrivals :
    iter 142 72826642 = 1 ∧ iter 93 655439777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72826642 ↔ P 655439777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 72826642 ≠ iter k 655439777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 987: u = 35 + 987*256 = 252707, B = 145559314, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 145559314 = 1 ∧ iter 162 1310033825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145559314 ↔ P 1310033825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 165988379. -/
theorem cell7_meet : iter 22 145559314 = iter 22 1310033825 := by
  decide +kernel
/-- Cell 8 at j = 987: u = 419 + 987*512 = 505763, B = 291319570, arrivals 79/190. -/
theorem cell8_arrivals :
    iter 79 291319570 = 1 ∧ iter 190 2621876129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291319570 ↔ P 2621876129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 291319570 ≠ iter k 2621876129 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 987: u = 675 + 987*1024 = 1011363, B = 582545170, arrivals 64/191. -/
theorem cell9_arrivals :
    iter 64 582545170 = 1 ∧ iter 191 5242906529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582545170 ↔ P 5242906529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 582545170 ≠ iter k 5242906529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 987: u = 163 + 987*2048 = 2021539, B = 1164406546, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 1164406546 = 1 ∧ iter 146 10479658913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164406546 ↔ P 10479658913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 2603. -/
theorem cell10_meet : iter 79 1164406546 = iter 79 10479658913 := by
  decide +kernel
/-- Cell 11 at j = 987: u = 1187 + 987*4096 = 4043939, B = 2329308946, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 2329308946 = 1 ∧ iter 101 20963780513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2329308946 ↔ P 20963780513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 2629361. -/
theorem cell11_meet : iter 51 2329308946 = iter 51 20963780513 := by
  decide +kernel
/-- Cell 12 at j = 987: u = 7331 + 987*8192 = 8092835, B = 4661473042, arrivals 240/167. -/
theorem cell12_arrivals :
    iter 240 4661473042 = 1 ∧ iter 167 41953257377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4661473042 ↔ P 41953257377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4661473042 ≠ iter k 41953257377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 987: u = 3235 + 987*16384 = 16174243, B = 9316364050, arrivals 138/168. -/
theorem cell13_arrivals :
    iter 138 9316364050 = 1 ∧ iter 168 83847276449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9316364050 ↔ P 83847276449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 9316364050 = iter 167 83847276449 := by
  decide +kernel
/-- Cell 14 at j = 987: u = 11427 + 987*32768 = 32353443, B = 18635583250, arrivals 150/196. -/
theorem cell14_arrivals :
    iter 150 18635583250 = 1 ∧ iter 196 167720249249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18635583250 ↔ P 167720249249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 18635583250 = iter 195 167720249249 := by
  decide +kernel
/-- Cell 16 at j = 987: u = 27811 + 987*131072 = 129395875, B = 74532024082, arrivals 290/290. -/
theorem cell16_arrivals :
    iter 290 74532024082 = 1 ∧ iter 290 670788216737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74532024082 ↔ P 670788216737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 147556415. -/
theorem cell16_meet : iter 28 74532024082 = iter 28 670788216737 := by
  decide +kernel
/-- Cell 17 at j = 987: u = 224419 + 987*262144 = 258960547, B = 149161275154, arrivals 115/245. -/
theorem cell17_arrivals :
    iter 115 149161275154 = 1 ∧ iter 245 1342451476385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149161275154 ↔ P 1342451476385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 149161275154 = iter 244 1342451476385 := by
  decide +kernel
/-- Cell 18 at j = 987: u = 93347 + 987*524288 = 517565603, B = 298117787410, arrivals 208/154. -/
theorem cell18_arrivals :
    iter 208 298117787410 = 1 ∧ iter 154 2683060086689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298117787410 ↔ P 2683060086689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 298117787410 = iter 207 2683060086689 := by
  decide +kernel
/-- Cell 28 at j = 987: u = 409824419 + 987*452984832 = 447505853603, B = 257763371675410, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 257763371675410 = 1 ∧ iter 251 2319870345078689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257763371675410 ↔ P 2319870345078689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 48494534780. -/
theorem cell28_meet : iter 52 257763371675410 = iter 52 2319870345078689 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 987: [0, 1, 2, 3, 6, 8, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1137106 ≠ iter k 10233953 ∧
    iter k 2274706 ≠ iter k 20472353 ∧
    iter k 4552210 ≠ iter k 40969889 ∧
    iter k 9102610 ≠ iter k 81923489 ∧
    iter k 72826642 ≠ iter k 655439777 ∧
    iter k 291319570 ≠ iter k 2621876129 ∧
    iter k 582545170 ≠ iter k 5242906529 ∧
    iter k 4661473042 ≠ iter k 41953257377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ987
