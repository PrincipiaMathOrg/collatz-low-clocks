set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2606.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2606, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2606 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2606.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2606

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










/-- Cell 0 at j = 2606: u = 0 + 2606*2 = 5212, B = 3002194, arrivals 166/66. -/
theorem cell0_arrivals :
    iter 166 3002194 = 1 ∧ iter 66 27019745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3002194 ↔ P 27019745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 3002194 = iter 165 27019745 := by
  decide +kernel
/-- Cell 1 at j = 2606: u = 1 + 2606*4 = 10425, B = 6004882, arrivals 67/94. -/
theorem cell1_arrivals :
    iter 67 6004882 = 1 ∧ iter 94 54043937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6004882 ↔ P 54043937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6004882 ≠ iter k 54043937 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2606: u = 7 + 2606*8 = 20855, B = 12012562, arrivals 65/68. -/
theorem cell2_arrivals :
    iter 65 12012562 = 1 ∧ iter 68 108113057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12012562 ↔ P 108113057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12012562 ≠ iter k 108113057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2606: u = 11 + 2606*16 = 41707, B = 24023314, arrivals 69/112. -/
theorem cell3_arrivals :
    iter 69 24023314 = 1 ∧ iter 112 216209825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24023314 ↔ P 216209825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24023314 ≠ iter k 216209825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2606: u = 19 + 2606*32 = 83411, B = 48044818, arrivals 67/132. -/
theorem cell4_arrivals :
    iter 67 48044818 = 1 ∧ iter 132 432403361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48044818 ↔ P 432403361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48044818 ≠ iter k 432403361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2606: u = 3 + 2606*64 = 166787, B = 96069394, arrivals 171/71. -/
theorem cell5_arrivals :
    iter 171 96069394 = 1 ∧ iter 71 864624545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96069394 ↔ P 864624545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 96069394 = iter 170 864624545 := by
  decide +kernel
/-- Cell 6 at j = 2606: u = 99 + 2606*128 = 333667, B = 192192274, arrivals 137/172. -/
theorem cell6_arrivals :
    iter 137 192192274 = 1 ∧ iter 172 1729730465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192192274 ↔ P 1729730465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 192192274 ≠ iter k 1729730465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2606: u = 35 + 2606*256 = 667171, B = 384290578, arrivals 200/73. -/
theorem cell7_arrivals :
    iter 200 384290578 = 1 ∧ iter 73 3458615201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384290578 ↔ P 3458615201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 384290578 ≠ iter k 3458615201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2606: u = 419 + 2606*512 = 1334691, B = 768782098, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 768782098 = 1 ∧ iter 101 6919038881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768782098 ↔ P 6919038881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 86585645. -/
theorem cell8_meet : iter 19 768782098 = iter 19 6919038881 := by
  decide +kernel
/-- Cell 9 at j = 2606: u = 675 + 2606*1024 = 2669219, B = 1537470226, arrivals 213/297. -/
theorem cell9_arrivals :
    iter 213 1537470226 = 1 ∧ iter 297 13837232033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1537470226 ↔ P 13837232033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 296, value 2. -/
theorem cell9_meet : iter 296 1537470226 = iter 296 13837232033 := by
  decide +kernel
/-- Cell 10 at j = 2606: u = 163 + 2606*2048 = 5337251, B = 3074256658, arrivals 141/214. -/
theorem cell10_arrivals :
    iter 141 3074256658 = 1 ∧ iter 214 27668309921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3074256658 ↔ P 27668309921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3074256658 ≠ iter k 27668309921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2606: u = 1187 + 2606*4096 = 10675363, B = 6149009170, arrivals 120/204. -/
theorem cell11_arrivals :
    iter 120 6149009170 = 1 ∧ iter 204 55341082529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6149009170 ↔ P 55341082529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6149009170 = iter 203 55341082529 := by
  decide +kernel
/-- Cell 12 at j = 2606: u = 7331 + 2606*8192 = 21355683, B = 12300873490, arrivals 75/143. -/
theorem cell12_arrivals :
    iter 75 12300873490 = 1 ∧ iter 143 110707861409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12300873490 ↔ P 110707861409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 12300873490 = iter 142 110707861409 := by
  decide +kernel
/-- Cell 13 at j = 2606: u = 3235 + 2606*16384 = 42699939, B = 24595164946, arrivals 144/122. -/
theorem cell13_arrivals :
    iter 144 24595164946 = 1 ∧ iter 122 221356484513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24595164946 ↔ P 221356484513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 24595164946 = iter 143 221356484513 := by
  decide +kernel
/-- Cell 14 at j = 2606: u = 11427 + 2606*32768 = 85404835, B = 49193185042, arrivals 80/218. -/
theorem cell14_arrivals :
    iter 80 49193185042 = 1 ∧ iter 218 442738665377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49193185042 ↔ P 442738665377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 49193185042 = iter 217 442738665377 := by
  decide +kernel
/-- Cell 16 at j = 2606: u = 27811 + 2606*131072 = 341601443, B = 196762431250, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 196762431250 = 1 ∧ iter 182 1770861881249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196762431250 ↔ P 1770861881249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 369763184. -/
theorem cell16_meet : iter 36 196762431250 = iter 36 1770861881249 := by
  decide +kernel
/-- Cell 17 at j = 2606: u = 224419 + 2606*262144 = 683371683, B = 393622089490, arrivals 221/148. -/
theorem cell17_arrivals :
    iter 221 393622089490 = 1 ∧ iter 148 3542598805409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393622089490 ↔ P 3542598805409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 393622089490 ≠ iter k 3542598805409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2606: u = 93347 + 2606*524288 = 1366387875, B = 787039416082, arrivals 268/211. -/
theorem cell18_arrivals :
    iter 268 787039416082 = 1 ∧ iter 211 7083354744737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787039416082 ↔ P 7083354744737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 787039416082 ≠ iter k 7083354744737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2606: u = 409824419 + 2606*452984832 = 1180888296611, B = 680191658848018, arrivals 154/170. -/
theorem cell28_arrivals :
    iter 154 680191658848018 = 1 ∧ iter 170 6121724929632161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680191658848018 ↔ P 6121724929632161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 169, value 2. -/
theorem cell28_meet : iter 169 680191658848018 = iter 169 6121724929632161 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2606: [1, 2, 3, 4, 6, 7, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6004882 ≠ iter k 54043937 ∧
    iter k 12012562 ≠ iter k 108113057 ∧
    iter k 24023314 ≠ iter k 216209825 ∧
    iter k 48044818 ≠ iter k 432403361 ∧
    iter k 192192274 ≠ iter k 1729730465 ∧
    iter k 384290578 ≠ iter k 3458615201 ∧
    iter k 3074256658 ≠ iter k 27668309921 ∧
    iter k 393622089490 ≠ iter k 3542598805409 ∧
    iter k 787039416082 ≠ iter k 7083354744737 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2606
