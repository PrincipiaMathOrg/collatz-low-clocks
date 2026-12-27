set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1223.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1223, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1223 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1223.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1223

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










/-- Cell 0 at j = 1223: u = 0 + 1223*2 = 2446, B = 1408978, arrivals 57/57. -/
theorem cell0_arrivals :
    iter 57 1408978 = 1 ∧ iter 57 12680801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1408978 ↔ P 12680801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 497. -/
theorem cell0_meet : iter 40 1408978 = iter 40 12680801 := by
  decide +kernel
/-- Cell 1 at j = 1223: u = 1 + 1223*4 = 4893, B = 2818450, arrivals 74/158. -/
theorem cell1_arrivals :
    iter 74 2818450 = 1 ∧ iter 158 25366049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2818450 ↔ P 25366049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 2818450 = iter 157 25366049 := by
  decide +kernel
/-- Cell 2 at j = 1223: u = 7 + 1223*8 = 9791, B = 5639698, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 5639698 = 1 ∧ iter 94 50757281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5639698 ↔ P 50757281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 19, value 635183. -/
theorem cell2_meet : iter 19 5639698 = iter 19 50757281 := by
  decide +kernel
/-- Cell 3 at j = 1223: u = 11 + 1223*16 = 19579, B = 11277586, arrivals 103/198. -/
theorem cell3_arrivals :
    iter 103 11277586 = 1 ∧ iter 198 101498273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11277586 ↔ P 101498273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11277586 ≠ iter k 101498273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1223: u = 19 + 1223*32 = 39155, B = 22553362, arrivals 199/161. -/
theorem cell4_arrivals :
    iter 199 22553362 = 1 ∧ iter 161 202980257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22553362 ↔ P 202980257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 22553362 = iter 198 202980257 := by
  decide +kernel
/-- Cell 5 at j = 1223: u = 3 + 1223*64 = 78275, B = 45086482, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 45086482 = 1 ∧ iter 135 405778337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45086482 ↔ P 405778337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 19280369. -/
theorem cell5_meet : iter 25 45086482 = iter 25 405778337 := by
  decide +kernel
/-- Cell 6 at j = 1223: u = 99 + 1223*128 = 156643, B = 90226450, arrivals 136/125. -/
theorem cell6_arrivals :
    iter 136 90226450 = 1 ∧ iter 125 812038049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90226450 ↔ P 812038049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 90226450 ≠ iter k 812038049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1223: u = 35 + 1223*256 = 313123, B = 180358930, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 180358930 = 1 ∧ iter 110 1623230369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180358930 ↔ P 1623230369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 1016813. -/
theorem cell7_meet : iter 36 180358930 = iter 36 1623230369 := by
  decide +kernel
/-- Cell 8 at j = 1223: u = 419 + 1223*512 = 626595, B = 360918802, arrivals 108/127. -/
theorem cell8_arrivals :
    iter 108 360918802 = 1 ∧ iter 127 3248269217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360918802 ↔ P 3248269217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 360918802 ≠ iter k 3248269217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1223: u = 675 + 1223*1024 = 1253027, B = 721743634, arrivals 109/158. -/
theorem cell9_arrivals :
    iter 109 721743634 = 1 ∧ iter 158 6495692705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721743634 ↔ P 6495692705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 721743634 ≠ iter k 6495692705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1223: u = 163 + 1223*2048 = 2504867, B = 1442803474, arrivals 224/167. -/
theorem cell10_arrivals :
    iter 224 1442803474 = 1 ∧ iter 167 12985231265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1442803474 ↔ P 12985231265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1442803474 ≠ iter k 12985231265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1223: u = 1187 + 1223*4096 = 5010595, B = 2886102802, arrivals 114/130. -/
theorem cell11_arrivals :
    iter 114 2886102802 = 1 ∧ iter 130 25974925217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2886102802 ↔ P 25974925217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 2886102802 = iter 129 25974925217 := by
  decide +kernel
/-- Cell 12 at j = 1223: u = 7331 + 1223*8192 = 10026147, B = 5775060754, arrivals 104/188. -/
theorem cell12_arrivals :
    iter 104 5775060754 = 1 ∧ iter 188 51975546785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5775060754 ↔ P 51975546785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5775060754 = iter 187 51975546785 := by
  decide +kernel
/-- Cell 13 at j = 1223: u = 3235 + 1223*16384 = 20040867, B = 11543539474, arrivals 170/132. -/
theorem cell13_arrivals :
    iter 170 11543539474 = 1 ∧ iter 132 103891855265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11543539474 ↔ P 103891855265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 11543539474 = iter 169 103891855265 := by
  decide +kernel
/-- Cell 14 at j = 1223: u = 11427 + 1223*32768 = 40086691, B = 23089934098, arrivals 101/101. -/
theorem cell14_arrivals :
    iter 101 23089934098 = 1 ∧ iter 101 207809406881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23089934098 ↔ P 207809406881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 11468. -/
theorem cell14_meet : iter 78 23089934098 = iter 78 207809406881 := by
  decide +kernel
/-- Cell 16 at j = 1223: u = 27811 + 1223*131072 = 160328867, B = 92349427474, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 92349427474 = 1 ∧ iter 200 831144847265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92349427474 ↔ P 831144847265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 308526995. -/
theorem cell16_meet : iter 32 92349427474 = iter 32 831144847265 := by
  decide +kernel
/-- Cell 17 at j = 1223: u = 224419 + 1223*262144 = 320826531, B = 184796081938, arrivals 201/136. -/
theorem cell17_arrivals :
    iter 201 184796081938 = 1 ∧ iter 136 1663164737441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184796081938 ↔ P 1663164737441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 184796081938 ≠ iter k 1663164737441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1223: u = 93347 + 1223*524288 = 641297571, B = 369387400978, arrivals 175/324. -/
theorem cell18_arrivals :
    iter 175 369387400978 = 1 ∧ iter 324 3324486608801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369387400978 ↔ P 3324486608801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 369387400978 ≠ iter k 3324486608801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1223: u = 409824419 + 1223*452984832 = 554410273955, B = 319340317798162, arrivals 180/218. -/
theorem cell28_arrivals :
    iter 180 319340317798162 = 1 ∧ iter 218 2874062860183457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319340317798162 ↔ P 2874062860183457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 319340317798162 = iter 217 2874062860183457 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1223: [3, 6, 8, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11277586 ≠ iter k 101498273 ∧
    iter k 90226450 ≠ iter k 812038049 ∧
    iter k 360918802 ≠ iter k 3248269217 ∧
    iter k 721743634 ≠ iter k 6495692705 ∧
    iter k 1442803474 ≠ iter k 12985231265 ∧
    iter k 184796081938 ≠ iter k 1663164737441 ∧
    iter k 369387400978 ≠ iter k 3324486608801 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1223
