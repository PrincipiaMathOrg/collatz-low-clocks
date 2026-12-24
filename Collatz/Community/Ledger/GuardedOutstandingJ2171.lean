set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2171.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2171, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2171 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2171.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2171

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










/-- Cell 0 at j = 2171: u = 0 + 2171*2 = 4342, B = 2501074, arrivals 77/91. -/
theorem cell0_arrivals :
    iter 77 2501074 = 1 ∧ iter 91 22509665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2501074 ↔ P 22509665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 2. -/
theorem cell0_meet : iter 90 2501074 = iter 90 22509665 := by
  decide +kernel
/-- Cell 1 at j = 2171: u = 1 + 2171*4 = 8685, B = 5002642, arrivals 59/92. -/
theorem cell1_arrivals :
    iter 59 5002642 = 1 ∧ iter 92 45023777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5002642 ↔ P 45023777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5002642 ≠ iter k 45023777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2171: u = 7 + 2171*8 = 17375, B = 10008082, arrivals 125/93. -/
theorem cell2_arrivals :
    iter 125 10008082 = 1 ∧ iter 93 90072737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10008082 ↔ P 90072737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 10008082 = iter 124 90072737 := by
  decide +kernel
/-- Cell 3 at j = 2171: u = 11 + 2171*16 = 34747, B = 20014354, arrivals 110/183. -/
theorem cell3_arrivals :
    iter 110 20014354 = 1 ∧ iter 183 180129185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20014354 ↔ P 180129185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20014354 ≠ iter k 180129185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2171: u = 19 + 2171*32 = 69491, B = 40026898, arrivals 111/230. -/
theorem cell4_arrivals :
    iter 111 40026898 = 1 ∧ iter 230 360242081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40026898 ↔ P 360242081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40026898 ≠ iter k 360242081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2171: u = 3 + 2171*64 = 138947, B = 80033554, arrivals 96/128. -/
theorem cell5_arrivals :
    iter 96 80033554 = 1 ∧ iter 128 720301985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80033554 ↔ P 720301985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 80033554 = iter 127 720301985 := by
  decide +kernel
/-- Cell 6 at j = 2171: u = 99 + 2171*128 = 277987, B = 160120594, arrivals 159/194. -/
theorem cell6_arrivals :
    iter 159 160120594 = 1 ∧ iter 194 1441085345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160120594 ↔ P 1441085345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 160120594 ≠ iter k 1441085345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2171: u = 35 + 2171*256 = 555811, B = 320147218, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 320147218 = 1 ∧ iter 98 2881324961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320147218 ↔ P 2881324961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 243386309. -/
theorem cell7_meet : iter 21 320147218 = iter 21 2881324961 := by
  decide +kernel
/-- Cell 8 at j = 2171: u = 419 + 2171*512 = 1111971, B = 640495378, arrivals 161/188. -/
theorem cell8_arrivals :
    iter 161 640495378 = 1 ∧ iter 188 5764458401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640495378 ↔ P 5764458401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 640495378 ≠ iter k 5764458401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2171: u = 675 + 2171*1024 = 2223779, B = 1280896786, arrivals 132/189. -/
theorem cell9_arrivals :
    iter 132 1280896786 = 1 ∧ iter 189 11528071073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1280896786 ↔ P 11528071073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1280896786 ≠ iter k 11528071073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2171: u = 163 + 2171*2048 = 4446371, B = 2561109778, arrivals 101/190. -/
theorem cell10_arrivals :
    iter 101 2561109778 = 1 ∧ iter 190 23049988001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2561109778 ↔ P 23049988001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2561109778 ≠ iter k 23049988001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2171: u = 1187 + 2171*4096 = 8893603, B = 5122715410, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 5122715410 = 1 ∧ iter 102 46104438689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5122715410 ↔ P 46104438689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 91, value 227. -/
theorem cell11_meet : iter 91 5122715410 = iter 91 46104438689 := by
  decide +kernel
/-- Cell 12 at j = 2171: u = 7331 + 2171*8192 = 17792163, B = 10248285970, arrivals 276/165. -/
theorem cell12_arrivals :
    iter 276 10248285970 = 1 ∧ iter 165 92234573729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10248285970 ↔ P 92234573729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10248285970 ≠ iter k 92234573729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2171: u = 3235 + 2171*16384 = 35572899, B = 20489989906, arrivals 220/136. -/
theorem cell13_arrivals :
    iter 220 20489989906 = 1 ∧ iter 136 184409909153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20489989906 ↔ P 184409909153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 20489989906 = iter 219 184409909153 := by
  decide +kernel
/-- Cell 14 at j = 2171: u = 11427 + 2171*32768 = 71150755, B = 40982834962, arrivals 175/156. -/
theorem cell14_arrivals :
    iter 175 40982834962 = 1 ∧ iter 156 368845514657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40982834962 ↔ P 368845514657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40982834962 ≠ iter k 368845514657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2171: u = 27811 + 2171*131072 = 284585123, B = 163921030930, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 163921030930 = 1 ∧ iter 169 1475289278369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163921030930 ↔ P 1475289278369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 324526268. -/
theorem cell16_meet : iter 28 163921030930 = iter 28 1475289278369 := by
  decide +kernel
/-- Cell 17 at j = 2171: u = 224419 + 2171*262144 = 569339043, B = 327939288850, arrivals 262/216. -/
theorem cell17_arrivals :
    iter 262 327939288850 = 1 ∧ iter 216 2951453599649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327939288850 ↔ P 2951453599649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 327939288850 = iter 261 2951453599649 := by
  decide +kernel
/-- Cell 18 at j = 2171: u = 93347 + 2171*524288 = 1138322595, B = 655673814802, arrivals 133/160. -/
theorem cell18_arrivals :
    iter 133 655673814802 = 1 ∧ iter 160 5901064333217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655673814802 ↔ P 5901064333217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 655673814802 ≠ iter k 5901064333217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2171: u = 409824419 + 2171*452984832 = 983839894691, B = 566691779342098, arrivals 268/230. -/
theorem cell28_arrivals :
    iter 268 566691779342098 = 1 ∧ iter 230 5100226014078881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566691779342098 ↔ P 5100226014078881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 566691779342098 = iter 267 5100226014078881 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2171: [1, 3, 4, 6, 8, 9, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5002642 ≠ iter k 45023777 ∧
    iter k 20014354 ≠ iter k 180129185 ∧
    iter k 40026898 ≠ iter k 360242081 ∧
    iter k 160120594 ≠ iter k 1441085345 ∧
    iter k 640495378 ≠ iter k 5764458401 ∧
    iter k 1280896786 ≠ iter k 11528071073 ∧
    iter k 2561109778 ≠ iter k 23049988001 ∧
    iter k 10248285970 ≠ iter k 92234573729 ∧
    iter k 40982834962 ≠ iter k 368845514657 ∧
    iter k 655673814802 ≠ iter k 5901064333217 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2171
