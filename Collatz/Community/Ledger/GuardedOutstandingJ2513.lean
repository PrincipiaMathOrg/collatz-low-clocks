set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2513.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2513, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2513 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2513.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2513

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










/-- Cell 0 at j = 2513: u = 0 + 2513*2 = 5026, B = 2895058, arrivals 82/150. -/
theorem cell0_arrivals :
    iter 82 2895058 = 1 ∧ iter 150 26055521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2895058 ↔ P 26055521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2895058 = iter 149 26055521 := by
  decide +kernel
/-- Cell 1 at j = 2513: u = 1 + 2513*4 = 10053, B = 5790610, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 5790610 = 1 ∧ iter 83 52115489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5790610 ↔ P 52115489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 154766. -/
theorem cell1_meet : iter 29 5790610 = iter 29 52115489 := by
  decide +kernel
/-- Cell 2 at j = 2513: u = 7 + 2513*8 = 20111, B = 11584018, arrivals 84/179. -/
theorem cell2_arrivals :
    iter 84 11584018 = 1 ∧ iter 179 104256161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11584018 ↔ P 104256161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11584018 ≠ iter k 104256161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2513: u = 11 + 2513*16 = 40219, B = 23166226, arrivals 123/123. -/
theorem cell3_arrivals :
    iter 123 23166226 = 1 ∧ iter 123 208496033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23166226 ↔ P 208496033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 743834. -/
theorem cell3_meet : iter 43 23166226 = iter 43 208496033 := by
  decide +kernel
/-- Cell 4 at j = 2513: u = 19 + 2513*32 = 80435, B = 46330642, arrivals 78/86. -/
theorem cell4_arrivals :
    iter 78 46330642 = 1 ∧ iter 86 416975777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46330642 ↔ P 416975777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 2. -/
theorem cell4_meet : iter 85 46330642 = iter 85 416975777 := by
  decide +kernel
/-- Cell 5 at j = 2513: u = 3 + 2513*64 = 160835, B = 92641042, arrivals 136/125. -/
theorem cell5_arrivals :
    iter 136 92641042 = 1 ∧ iter 125 833769377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92641042 ↔ P 833769377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92641042 ≠ iter k 833769377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2513: u = 99 + 2513*128 = 321763, B = 185335570, arrivals 137/126. -/
theorem cell6_arrivals :
    iter 137 185335570 = 1 ∧ iter 126 1668020129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185335570 ↔ P 1668020129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 185335570 ≠ iter k 1668020129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2513: u = 35 + 2513*256 = 643363, B = 370577170, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 370577170 = 1 ∧ iter 165 3335194529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370577170 ↔ P 3335194529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 55649342. -/
theorem cell7_meet : iter 17 370577170 = iter 17 3335194529 := by
  decide +kernel
/-- Cell 8 at j = 2513: u = 419 + 2513*512 = 1287075, B = 741355282, arrivals 90/128. -/
theorem cell8_arrivals :
    iter 90 741355282 = 1 ∧ iter 128 6672197537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741355282 ↔ P 6672197537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 741355282 = iter 127 6672197537 := by
  decide +kernel
/-- Cell 9 at j = 2513: u = 675 + 2513*1024 = 2573987, B = 1482616594, arrivals 83/159. -/
theorem cell9_arrivals :
    iter 83 1482616594 = 1 ∧ iter 159 13343549345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1482616594 ↔ P 13343549345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 1482616594 = iter 158 13343549345 := by
  decide +kernel
/-- Cell 10 at j = 2513: u = 163 + 2513*2048 = 5146787, B = 2964549394, arrivals 168/160. -/
theorem cell10_arrivals :
    iter 168 2964549394 = 1 ∧ iter 160 26680944545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2964549394 ↔ P 26680944545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2964549394 = iter 167 26680944545 := by
  decide +kernel
/-- Cell 11 at j = 2513: u = 1187 + 2513*4096 = 10294435, B = 5929594642, arrivals 177/131. -/
theorem cell11_arrivals :
    iter 177 5929594642 = 1 ∧ iter 131 53366351777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5929594642 ↔ P 53366351777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 5929594642 = iter 176 53366351777 := by
  decide +kernel
/-- Cell 12 at j = 2513: u = 7331 + 2513*8192 = 20593827, B = 11862044434, arrivals 94/178. -/
theorem cell12_arrivals :
    iter 94 11862044434 = 1 ∧ iter 178 106758399905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11862044434 ↔ P 106758399905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 11862044434 = iter 177 106758399905 := by
  decide +kernel
/-- Cell 13 at j = 2513: u = 3235 + 2513*16384 = 41176227, B = 23717506834, arrivals 133/236. -/
theorem cell13_arrivals :
    iter 133 23717506834 = 1 ∧ iter 236 213457561505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23717506834 ↔ P 213457561505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23717506834 ≠ iter k 213457561505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2513: u = 11427 + 2513*32768 = 82357411, B = 47437868818, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 47437868818 = 1 ∧ iter 161 426940819361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47437868818 ↔ P 426940819361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 4765250. -/
theorem cell14_meet : iter 64 47437868818 = iter 64 426940819361 := by
  decide +kernel
/-- Cell 16 at j = 2513: u = 27811 + 2513*131072 = 329411747, B = 189741166354, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 189741166354 = 1 ∧ iter 120 1707670497185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189741166354 ↔ P 1707670497185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 158474918. -/
theorem cell16_meet : iter 34 189741166354 = iter 34 1707670497185 := by
  decide +kernel
/-- Cell 17 at j = 2513: u = 224419 + 2513*262144 = 658992291, B = 379579559698, arrivals 137/137. -/
theorem cell17_arrivals :
    iter 137 379579559698 = 1 ∧ iter 137 3416216037281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379579559698 ↔ P 3416216037281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 470738. -/
theorem cell17_meet : iter 64 379579559698 = iter 64 3416216037281 := by
  decide +kernel
/-- Cell 18 at j = 2513: u = 93347 + 2513*524288 = 1317629091, B = 758954356498, arrivals 241/241. -/
theorem cell18_arrivals :
    iter 241 758954356498 = 1 ∧ iter 241 6830589208481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758954356498 ↔ P 6830589208481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 137, value 883244. -/
theorem cell18_meet : iter 137 758954356498 = iter 137 6830589208481 := by
  decide +kernel
/-- Cell 28 at j = 2513: u = 409824419 + 2513*452984832 = 1138760707235, B = 655926167367442, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 655926167367442 = 1 ∧ iter 227 5903335506306977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655926167367442 ↔ P 5903335506306977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 20359190. -/
theorem cell28_meet : iter 82 655926167367442 = iter 82 5903335506306977 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2513: [2, 5, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11584018 ≠ iter k 104256161 ∧
    iter k 92641042 ≠ iter k 833769377 ∧
    iter k 185335570 ≠ iter k 1668020129 ∧
    iter k 23717506834 ≠ iter k 213457561505 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2513
