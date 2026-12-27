set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2042.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2042, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2042 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2042.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2042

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










/-- Cell 0 at j = 2042: u = 0 + 2042*2 = 4084, B = 2352466, arrivals 88/115. -/
theorem cell0_arrivals :
    iter 88 2352466 = 1 ∧ iter 115 21172193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2352466 ↔ P 21172193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2352466 ≠ iter k 21172193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2042: u = 1 + 2042*4 = 8169, B = 4705426, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 4705426 = 1 ∧ iter 127 42348833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4705426 ↔ P 42348833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 353306. -/
theorem cell1_meet : iter 18 4705426 = iter 18 42348833 := by
  decide +kernel
/-- Cell 2 at j = 2042: u = 7 + 2042*8 = 16343, B = 9413650, arrivals 109/139. -/
theorem cell2_arrivals :
    iter 109 9413650 = 1 ∧ iter 139 84722849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9413650 ↔ P 84722849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 9413650 = iter 138 84722849 := by
  decide +kernel
/-- Cell 3 at j = 2042: u = 11 + 2042*16 = 32683, B = 18825490, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 18825490 = 1 ∧ iter 91 169429409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18825490 ↔ P 169429409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 255008. -/
theorem cell3_meet : iter 49 18825490 = iter 49 169429409 := by
  decide +kernel
/-- Cell 4 at j = 2042: u = 19 + 2042*32 = 65363, B = 37649170, arrivals 111/176. -/
theorem cell4_arrivals :
    iter 111 37649170 = 1 ∧ iter 176 338842529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37649170 ↔ P 338842529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37649170 ≠ iter k 338842529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2042: u = 3 + 2042*64 = 130691, B = 75278098, arrivals 120/177. -/
theorem cell5_arrivals :
    iter 120 75278098 = 1 ∧ iter 177 677502881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75278098 ↔ P 677502881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75278098 ≠ iter k 677502881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2042: u = 99 + 2042*128 = 261475, B = 150609682, arrivals 197/197. -/
theorem cell6_arrivals :
    iter 197 150609682 = 1 ∧ iter 197 1355487137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150609682 ↔ P 1355487137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 13585502. -/
theorem cell6_meet : iter 32 150609682 = iter 32 1355487137 := by
  decide +kernel
/-- Cell 7 at j = 2042: u = 35 + 2042*256 = 522787, B = 301125394, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 301125394 = 1 ∧ iter 95 2710128545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301125394 ↔ P 2710128545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 72, value 1064. -/
theorem cell7_meet : iter 72 301125394 = iter 72 2710128545 := by
  decide +kernel
/-- Cell 8 at j = 2042: u = 419 + 2042*512 = 1045923, B = 602451730, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 602451730 = 1 ∧ iter 153 5422065569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602451730 ↔ P 5422065569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 229001681. -/
theorem cell8_meet : iter 22 602451730 = iter 22 5422065569 := by
  decide +kernel
/-- Cell 9 at j = 2042: u = 675 + 2042*1024 = 2091683, B = 1204809490, arrivals 200/181. -/
theorem cell9_arrivals :
    iter 200 1204809490 = 1 ∧ iter 181 10843285409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204809490 ↔ P 10843285409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1204809490 ≠ iter k 10843285409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2042: u = 163 + 2042*2048 = 4182179, B = 2408935186, arrivals 147/136. -/
theorem cell10_arrivals :
    iter 147 2408935186 = 1 ∧ iter 136 21680416673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2408935186 ↔ P 21680416673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2408935186 ≠ iter k 21680416673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2042: u = 1187 + 2042*4096 = 8365219, B = 4818366226, arrivals 183/202. -/
theorem cell11_arrivals :
    iter 183 4818366226 = 1 ∧ iter 202 43365296033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4818366226 ↔ P 43365296033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4818366226 ≠ iter k 43365296033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2042: u = 7331 + 2042*8192 = 16735395, B = 9639587602, arrivals 100/241. -/
theorem cell12_arrivals :
    iter 100 9639587602 = 1 ∧ iter 241 86756288417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9639587602 ↔ P 86756288417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9639587602 ≠ iter k 86756288417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2042: u = 3235 + 2042*16384 = 33459363, B = 19272593170, arrivals 147/128. -/
theorem cell13_arrivals :
    iter 147 19272593170 = 1 ∧ iter 128 173453338529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19272593170 ↔ P 173453338529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19272593170 ≠ iter k 173453338529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2042: u = 11427 + 2042*32768 = 66923683, B = 38548041490, arrivals 159/205. -/
theorem cell14_arrivals :
    iter 159 38548041490 = 1 ∧ iter 205 346932373409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38548041490 ↔ P 346932373409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 38548041490 = iter 204 346932373409 := by
  decide +kernel
/-- Cell 16 at j = 2042: u = 27811 + 2042*131072 = 267676835, B = 154181857042, arrivals 104/150. -/
theorem cell16_arrivals :
    iter 104 154181857042 = 1 ∧ iter 150 1387636713377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154181857042 ↔ P 1387636713377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 154181857042 = iter 149 1387636713377 := by
  decide +kernel
/-- Cell 17 at j = 2042: u = 224419 + 2042*262144 = 535522467, B = 308460941074, arrivals 216/246. -/
theorem cell17_arrivals :
    iter 216 308460941074 = 1 ∧ iter 246 2776148469665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308460941074 ↔ P 2776148469665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 245, value 2. -/
theorem cell17_meet : iter 245 308460941074 = iter 245 2776148469665 := by
  decide +kernel
/-- Cell 18 at j = 2042: u = 93347 + 2042*524288 = 1070689443, B = 616717119250, arrivals 152/136. -/
theorem cell18_arrivals :
    iter 152 616717119250 = 1 ∧ iter 136 5550454073249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616717119250 ↔ P 5550454073249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 616717119250 = iter 151 5550454073249 := by
  decide +kernel
/-- Cell 28 at j = 2042: u = 409824419 + 2042*452984832 = 925404851363, B = 533033194385170, arrivals 195/279. -/
theorem cell28_arrivals :
    iter 195 533033194385170 = 1 ∧ iter 279 4797298749466529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533033194385170 ↔ P 4797298749466529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 278, value 2. -/
theorem cell28_meet : iter 278 533033194385170 = iter 278 4797298749466529 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2042: [0, 4, 5, 9, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2352466 ≠ iter k 21172193 ∧
    iter k 37649170 ≠ iter k 338842529 ∧
    iter k 75278098 ≠ iter k 677502881 ∧
    iter k 1204809490 ≠ iter k 10843285409 ∧
    iter k 2408935186 ≠ iter k 21680416673 ∧
    iter k 4818366226 ≠ iter k 43365296033 ∧
    iter k 9639587602 ≠ iter k 86756288417 ∧
    iter k 19272593170 ≠ iter k 173453338529 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2042
