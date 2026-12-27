set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3406.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3406, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3406 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3406.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3406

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










/-- Cell 0 at j = 3406: u = 0 + 3406*2 = 6812, B = 3923794, arrivals 103/168. -/
theorem cell0_arrivals :
    iter 103 3923794 = 1 ∧ iter 168 35314145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3923794 ↔ P 35314145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3923794 ≠ iter k 35314145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3406: u = 1 + 3406*4 = 13625, B = 7848082, arrivals 253/142. -/
theorem cell1_arrivals :
    iter 253 7848082 = 1 ∧ iter 142 70632737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7848082 ↔ P 70632737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7848082 ≠ iter k 70632737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3406: u = 7 + 3406*8 = 27255, B = 15698962, arrivals 70/208. -/
theorem cell2_arrivals :
    iter 70 15698962 = 1 ∧ iter 208 141290657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15698962 ↔ P 141290657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 15698962 = iter 207 141290657 := by
  decide +kernel
/-- Cell 3 at j = 3406: u = 11 + 3406*16 = 54507, B = 31396114, arrivals 228/71. -/
theorem cell3_arrivals :
    iter 228 31396114 = 1 ∧ iter 71 282565025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31396114 ↔ P 282565025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31396114 ≠ iter k 282565025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3406: u = 19 + 3406*32 = 109011, B = 62790418, arrivals 107/191. -/
theorem cell4_arrivals :
    iter 107 62790418 = 1 ∧ iter 191 565113761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62790418 ↔ P 565113761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 62790418 = iter 190 565113761 := by
  decide +kernel
/-- Cell 5 at j = 3406: u = 3 + 3406*64 = 217987, B = 125560594, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 125560594 = 1 ∧ iter 135 1130045345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125560594 ↔ P 1130045345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 4247246. -/
theorem cell5_meet : iter 35 125560594 = iter 35 1130045345 := by
  decide +kernel
/-- Cell 6 at j = 3406: u = 99 + 3406*128 = 436067, B = 251174674, arrivals 109/74. -/
theorem cell6_arrivals :
    iter 109 251174674 = 1 ∧ iter 74 2260572065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251174674 ↔ P 2260572065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 251174674 ≠ iter k 2260572065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3406: u = 35 + 3406*256 = 871971, B = 502255378, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 502255378 = 1 ∧ iter 148 4520298401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502255378 ↔ P 4520298401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 7070942. -/
theorem cell7_meet : iter 22 502255378 = iter 22 4520298401 := by
  decide +kernel
/-- Cell 8 at j = 3406: u = 419 + 3406*512 = 1744291, B = 1004711698, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1004711698 = 1 ∧ iter 176 9042405281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004711698 ↔ P 9042405281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 113157695. -/
theorem cell8_meet : iter 19 1004711698 = iter 19 9042405281 := by
  decide +kernel
/-- Cell 9 at j = 3406: u = 675 + 3406*1024 = 3488419, B = 2009329426, arrivals 177/188. -/
theorem cell9_arrivals :
    iter 177 2009329426 = 1 ∧ iter 188 18083964833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2009329426 ↔ P 18083964833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2009329426 ≠ iter k 18083964833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3406: u = 163 + 3406*2048 = 6975651, B = 4017975058, arrivals 113/140. -/
theorem cell10_arrivals :
    iter 113 4017975058 = 1 ∧ iter 140 36161775521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4017975058 ↔ P 36161775521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4017975058 ≠ iter k 36161775521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3406: u = 1187 + 3406*4096 = 13952163, B = 8036445970, arrivals 263/141. -/
theorem cell11_arrivals :
    iter 263 8036445970 = 1 ∧ iter 141 72328013729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8036445970 ↔ P 72328013729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 262, value 2. -/
theorem cell11_meet : iter 262 8036445970 = iter 262 72328013729 := by
  decide +kernel
/-- Cell 12 at j = 3406: u = 7331 + 3406*8192 = 27909283, B = 16075747090, arrivals 80/80. -/
theorem cell12_arrivals :
    iter 80 16075747090 = 1 ∧ iter 80 144681723809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16075747090 ↔ P 144681723809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 839171. -/
theorem cell12_meet : iter 38 16075747090 = iter 38 144681723809 := by
  decide +kernel
/-- Cell 13 at j = 3406: u = 3235 + 3406*16384 = 55807139, B = 32144912146, arrivals 219/146. -/
theorem cell13_arrivals :
    iter 219 32144912146 = 1 ∧ iter 146 289304209313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32144912146 ↔ P 289304209313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32144912146 ≠ iter k 289304209313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3406: u = 11427 + 3406*32768 = 111619235, B = 64292679442, arrivals 144/147. -/
theorem cell14_arrivals :
    iter 144 64292679442 = 1 ∧ iter 147 578634114977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64292679442 ↔ P 578634114977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64292679442 ≠ iter k 578634114977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3406: u = 27811 + 3406*131072 = 446459043, B = 257160408850, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 257160408850 = 1 ∧ iter 119 2314443679649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257160408850 ↔ P 2314443679649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 483265280. -/
theorem cell16_meet : iter 36 257160408850 = iter 36 2314443679649 := by
  decide +kernel
/-- Cell 17 at j = 3406: u = 224419 + 3406*262144 = 893086883, B = 514418044690, arrivals 223/185. -/
theorem cell17_arrivals :
    iter 223 514418044690 = 1 ∧ iter 185 4629762402209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514418044690 ↔ P 4629762402209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 514418044690 = iter 222 4629762402209 := by
  decide +kernel
/-- Cell 18 at j = 3406: u = 93347 + 3406*524288 = 1785818275, B = 1028631326482, arrivals 140/232. -/
theorem cell18_arrivals :
    iter 140 1028631326482 = 1 ∧ iter 232 9257681938337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028631326482 ↔ P 9257681938337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1028631326482 = iter 231 9257681938337 := by
  decide +kernel
/-- Cell 28 at j = 3406: u = 409824419 + 3406*452984832 = 1543276162211, B = 888927069433618, arrivals 267/332. -/
theorem cell28_arrivals :
    iter 267 888927069433618 = 1 ∧ iter 332 8000343624902561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888927069433618 ↔ P 8000343624902561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 888927069433618 ≠ iter k 8000343624902561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3406: [0, 1, 3, 6, 9, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3923794 ≠ iter k 35314145 ∧
    iter k 7848082 ≠ iter k 70632737 ∧
    iter k 31396114 ≠ iter k 282565025 ∧
    iter k 251174674 ≠ iter k 2260572065 ∧
    iter k 2009329426 ≠ iter k 18083964833 ∧
    iter k 4017975058 ≠ iter k 36161775521 ∧
    iter k 32144912146 ≠ iter k 289304209313 ∧
    iter k 64292679442 ≠ iter k 578634114977 ∧
    iter k 888927069433618 ≠ iter k 8000343624902561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3406
