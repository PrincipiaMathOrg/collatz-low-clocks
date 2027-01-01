set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3824.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3824, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3824 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3824.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3824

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










/-- Cell 0 at j = 3824: u = 0 + 3824*2 = 7648, B = 4405330, arrivals 111/100. -/
theorem cell0_arrivals :
    iter 111 4405330 = 1 ∧ iter 100 39647969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4405330 ↔ P 39647969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4405330 ≠ iter k 39647969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3824: u = 1 + 3824*4 = 15297, B = 8811154, arrivals 120/128. -/
theorem cell1_arrivals :
    iter 120 8811154 = 1 ∧ iter 128 79300385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8811154 ↔ P 79300385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 8811154 = iter 127 79300385 := by
  decide +kernel
/-- Cell 2 at j = 3824: u = 7 + 3824*8 = 30599, B = 17625106, arrivals 140/148. -/
theorem cell2_arrivals :
    iter 140 17625106 = 1 ∧ iter 148 158625953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17625106 ↔ P 158625953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 17625106 = iter 147 158625953 := by
  decide +kernel
/-- Cell 3 at j = 3824: u = 11 + 3824*16 = 61195, B = 35248402, arrivals 130/103. -/
theorem cell3_arrivals :
    iter 130 35248402 = 1 ∧ iter 103 317235617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35248402 ↔ P 317235617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35248402 ≠ iter k 317235617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3824: u = 19 + 3824*32 = 122387, B = 70494994, arrivals 66/131. -/
theorem cell4_arrivals :
    iter 66 70494994 = 1 ∧ iter 131 634454945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70494994 ↔ P 634454945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70494994 ≠ iter k 634454945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3824: u = 3 + 3824*64 = 244739, B = 140969746, arrivals 154/67. -/
theorem cell5_arrivals :
    iter 154 140969746 = 1 ∧ iter 67 1268727713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140969746 ↔ P 1268727713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140969746 ≠ iter k 1268727713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3824: u = 99 + 3824*128 = 489571, B = 281992978, arrivals 133/190. -/
theorem cell6_arrivals :
    iter 133 281992978 = 1 ∧ iter 190 2537936801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281992978 ↔ P 2537936801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 281992978 ≠ iter k 2537936801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3824: u = 35 + 3824*256 = 978979, B = 563891986, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 563891986 = 1 ∧ iter 134 5075027873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563891986 ↔ P 5075027873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56452871. -/
theorem cell7_meet : iter 16 563891986 = iter 16 5075027873 := by
  decide +kernel
/-- Cell 8 at j = 3824: u = 419 + 3824*512 = 1958307, B = 1127984914, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1127984914 = 1 ∧ iter 146 10151864225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127984914 ↔ P 10151864225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 84694394. -/
theorem cell8_meet : iter 18 1127984914 = iter 18 10151864225 := by
  decide +kernel
/-- Cell 9 at j = 3824: u = 675 + 3824*1024 = 3916451, B = 2255875858, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2255875858 = 1 ∧ iter 109 20302882721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2255875858 ↔ P 20302882721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 17864480. -/
theorem cell9_meet : iter 26 2255875858 = iter 26 20302882721 := by
  decide +kernel
/-- Cell 10 at j = 3824: u = 163 + 3824*2048 = 7831715, B = 4511067922, arrivals 121/194. -/
theorem cell10_arrivals :
    iter 121 4511067922 = 1 ∧ iter 194 40599611297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4511067922 ↔ P 40599611297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4511067922 ≠ iter k 40599611297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3824: u = 1187 + 3824*4096 = 15664291, B = 9022631698, arrivals 222/222. -/
theorem cell11_arrivals :
    iter 222 9022631698 = 1 ∧ iter 222 81203685281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9022631698 ↔ P 81203685281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 19335368. -/
theorem cell11_meet : iter 58 9022631698 = iter 58 81203685281 := by
  decide +kernel
/-- Cell 12 at j = 3824: u = 7331 + 3824*8192 = 31333539, B = 18048118546, arrivals 112/158. -/
theorem cell12_arrivals :
    iter 112 18048118546 = 1 ∧ iter 158 162433066913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18048118546 ↔ P 162433066913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18048118546 = iter 157 162433066913 := by
  decide +kernel
/-- Cell 13 at j = 3824: u = 3235 + 3824*16384 = 62655651, B = 36089655058, arrivals 113/159. -/
theorem cell13_arrivals :
    iter 113 36089655058 = 1 ∧ iter 159 324806895521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36089655058 ↔ P 324806895521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 36089655058 = iter 158 324806895521 := by
  decide +kernel
/-- Cell 14 at j = 3824: u = 11427 + 3824*32768 = 125316259, B = 72182165266, arrivals 144/114. -/
theorem cell14_arrivals :
    iter 144 72182165266 = 1 ∧ iter 114 649639487393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72182165266 ↔ P 649639487393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 72182165266 = iter 143 649639487393 := by
  decide +kernel
/-- Cell 16 at j = 3824: u = 27811 + 3824*131072 = 501247139, B = 288718352146, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 288718352146 = 1 ∧ iter 165 2598465169313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288718352146 ↔ P 2598465169313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 8268230. -/
theorem cell16_meet : iter 88 288718352146 = iter 88 2598465169313 := by
  decide +kernel
/-- Cell 17 at j = 3824: u = 224419 + 3824*262144 = 1002663075, B = 577533931282, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 577533931282 = 1 ∧ iter 155 5197805381537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577533931282 ↔ P 5197805381537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 27163712. -/
theorem cell17_meet : iter 54 577533931282 = iter 54 5197805381537 := by
  decide +kernel
/-- Cell 18 at j = 3824: u = 93347 + 3824*524288 = 2004970659, B = 1154863099666, arrivals 145/118. -/
theorem cell18_arrivals :
    iter 145 1154863099666 = 1 ∧ iter 118 10393767896993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154863099666 ↔ P 10393767896993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1154863099666 ≠ iter k 10393767896993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3824: u = 409824419 + 3824*452984832 = 1732623821987, B = 997991321464594, arrivals 291/172. -/
theorem cell28_arrivals :
    iter 291 997991321464594 = 1 ∧ iter 172 8981921893181345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997991321464594 ↔ P 8981921893181345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 997991321464594 ≠ iter k 8981921893181345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3824: [0, 3, 4, 5, 6, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4405330 ≠ iter k 39647969 ∧
    iter k 35248402 ≠ iter k 317235617 ∧
    iter k 70494994 ≠ iter k 634454945 ∧
    iter k 140969746 ≠ iter k 1268727713 ∧
    iter k 281992978 ≠ iter k 2537936801 ∧
    iter k 4511067922 ≠ iter k 40599611297 ∧
    iter k 1154863099666 ≠ iter k 10393767896993 ∧
    iter k 997991321464594 ≠ iter k 8981921893181345 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3824
