set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3848.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3848, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3848 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3848.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3848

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










/-- Cell 0 at j = 3848: u = 0 + 3848*2 = 7696, B = 4432978, arrivals 119/165. -/
theorem cell0_arrivals :
    iter 119 4432978 = 1 ∧ iter 165 39896801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4432978 ↔ P 39896801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4432978 = iter 164 39896801 := by
  decide +kernel
/-- Cell 1 at j = 3848: u = 1 + 3848*4 = 15393, B = 8866450, arrivals 74/180. -/
theorem cell1_arrivals :
    iter 74 8866450 = 1 ∧ iter 180 79798049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8866450 ↔ P 79798049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 8866450 = iter 179 79798049 := by
  decide +kernel
/-- Cell 2 at j = 3848: u = 7 + 3848*8 = 30791, B = 17735698, arrivals 75/97. -/
theorem cell2_arrivals :
    iter 75 17735698 = 1 ∧ iter 97 159621281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17735698 ↔ P 159621281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 17735698 = iter 96 159621281 := by
  decide +kernel
/-- Cell 3 at j = 3848: u = 11 + 3848*16 = 61579, B = 35469586, arrivals 160/130. -/
theorem cell3_arrivals :
    iter 160 35469586 = 1 ∧ iter 130 319226273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35469586 ↔ P 319226273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 35469586 = iter 159 319226273 := by
  decide +kernel
/-- Cell 4 at j = 3848: u = 19 + 3848*32 = 123155, B = 70937362, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 70937362 = 1 ∧ iter 142 638436257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70937362 ↔ P 638436257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 3370556. -/
theorem cell4_meet : iter 25 70937362 = iter 25 638436257 := by
  decide +kernel
/-- Cell 5 at j = 3848: u = 3 + 3848*64 = 246275, B = 141854482, arrivals 170/100. -/
theorem cell5_arrivals :
    iter 170 141854482 = 1 ∧ iter 100 1276690337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141854482 ↔ P 1276690337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 141854482 = iter 169 1276690337 := by
  decide +kernel
/-- Cell 6 at j = 3848: u = 99 + 3848*128 = 492643, B = 283762450, arrivals 133/144. -/
theorem cell6_arrivals :
    iter 133 283762450 = 1 ∧ iter 144 2553862049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283762450 ↔ P 2553862049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 283762450 ≠ iter k 2553862049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3848: u = 35 + 3848*256 = 985123, B = 567430930, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 567430930 = 1 ∧ iter 164 5106878369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567430930 ↔ P 5106878369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56807165. -/
theorem cell7_meet : iter 16 567430930 = iter 16 5106878369 := by
  decide +kernel
/-- Cell 8 at j = 3848: u = 419 + 3848*512 = 1970595, B = 1135062802, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1135062802 = 1 ∧ iter 146 10215565217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135062802 ↔ P 10215565217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 85225835. -/
theorem cell8_meet : iter 18 1135062802 = iter 18 10215565217 := by
  decide +kernel
/-- Cell 9 at j = 3848: u = 675 + 3848*1024 = 3941027, B = 2270031634, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2270031634 = 1 ∧ iter 128 20430284705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2270031634 ↔ P 20430284705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 47937548. -/
theorem cell9_meet : iter 23 2270031634 = iter 23 20430284705 := by
  decide +kernel
/-- Cell 10 at j = 3848: u = 163 + 3848*2048 = 7880867, B = 4539379474, arrivals 175/156. -/
theorem cell10_arrivals :
    iter 175 4539379474 = 1 ∧ iter 156 40854415265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4539379474 ↔ P 40854415265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4539379474 ≠ iter k 40854415265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3848: u = 1187 + 3848*4096 = 15762595, B = 9079254802, arrivals 106/84. -/
theorem cell11_arrivals :
    iter 106 9079254802 = 1 ∧ iter 84 81713293217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9079254802 ↔ P 81713293217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 2. -/
theorem cell11_meet : iter 105 9079254802 = iter 105 81713293217 := by
  decide +kernel
/-- Cell 12 at j = 3848: u = 7331 + 3848*8192 = 31530147, B = 18161364754, arrivals 280/196. -/
theorem cell12_arrivals :
    iter 280 18161364754 = 1 ∧ iter 196 163452282785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18161364754 ↔ P 163452282785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 279, value 2. -/
theorem cell12_meet : iter 279 18161364754 = iter 279 163452282785 := by
  decide +kernel
/-- Cell 13 at j = 3848: u = 3235 + 3848*16384 = 63048867, B = 36316147474, arrivals 159/216. -/
theorem cell13_arrivals :
    iter 159 36316147474 = 1 ∧ iter 216 326845327265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36316147474 ↔ P 326845327265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36316147474 ≠ iter k 326845327265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3848: u = 11427 + 3848*32768 = 126102691, B = 72635150098, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 72635150098 = 1 ∧ iter 225 653716350881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72635150098 ↔ P 653716350881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 323552333. -/
theorem cell14_meet : iter 30 72635150098 = iter 30 653716350881 := by
  decide +kernel
/-- Cell 16 at j = 3848: u = 27811 + 3848*131072 = 504392867, B = 290530291474, arrivals 192/284. -/
theorem cell16_arrivals :
    iter 192 290530291474 = 1 ∧ iter 284 2614772623265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290530291474 ↔ P 2614772623265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 283, value 2. -/
theorem cell16_meet : iter 283 290530291474 = iter 283 2614772623265 := by
  decide +kernel
/-- Cell 17 at j = 3848: u = 224419 + 3848*262144 = 1008954531, B = 581157809938, arrivals 136/323. -/
theorem cell17_arrivals :
    iter 136 581157809938 = 1 ∧ iter 323 5230420289441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581157809938 ↔ P 5230420289441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 581157809938 ≠ iter k 5230420289441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3848: u = 93347 + 3848*524288 = 2017553571, B = 1162110856978, arrivals 113/183. -/
theorem cell18_arrivals :
    iter 113 1162110856978 = 1 ∧ iter 183 10458997712801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162110856978 ↔ P 10458997712801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1162110856978 = iter 182 10458997712801 := by
  decide +kernel
/-- Cell 28 at j = 3848: u = 409824419 + 3848*452984832 = 1743495457955, B = 1004253383782162, arrivals 199/207. -/
theorem cell28_arrivals :
    iter 199 1004253383782162 = 1 ∧ iter 207 9038280454039457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004253383782162 ↔ P 9038280454039457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 1004253383782162 = iter 206 9038280454039457 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3848: [6, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 283762450 ≠ iter k 2553862049 ∧
    iter k 4539379474 ≠ iter k 40854415265 ∧
    iter k 36316147474 ≠ iter k 326845327265 ∧
    iter k 581157809938 ≠ iter k 5230420289441 :=
  ⟨cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3848
