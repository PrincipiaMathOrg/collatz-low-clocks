set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2915.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2915, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2915 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2915.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2915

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










/-- Cell 0 at j = 2915: u = 0 + 2915*2 = 5830, B = 3358162, arrivals 117/79. -/
theorem cell0_arrivals :
    iter 117 3358162 = 1 ∧ iter 79 30223457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3358162 ↔ P 30223457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3358162 = iter 116 30223457 := by
  decide +kernel
/-- Cell 1 at j = 2915: u = 1 + 2915*4 = 11661, B = 6716818, arrivals 80/137. -/
theorem cell1_arrivals :
    iter 80 6716818 = 1 ∧ iter 137 60451361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6716818 ↔ P 60451361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6716818 ≠ iter k 60451361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2915: u = 7 + 2915*8 = 23327, B = 13436434, arrivals 165/111. -/
theorem cell2_arrivals :
    iter 165 13436434 = 1 ∧ iter 111 120927905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13436434 ↔ P 120927905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 13436434 = iter 164 120927905 := by
  decide +kernel
/-- Cell 3 at j = 2915: u = 11 + 2915*16 = 46651, B = 26871058, arrivals 82/158. -/
theorem cell3_arrivals :
    iter 82 26871058 = 1 ∧ iter 158 241839521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26871058 ↔ P 241839521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 26871058 = iter 157 241839521 := by
  decide +kernel
/-- Cell 4 at j = 2915: u = 19 + 2915*32 = 93299, B = 53740306, arrivals 94/110. -/
theorem cell4_arrivals :
    iter 94 53740306 = 1 ∧ iter 110 483662753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53740306 ↔ P 483662753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 53740306 = iter 109 483662753 := by
  decide +kernel
/-- Cell 5 at j = 2915: u = 3 + 2915*64 = 186563, B = 107460370, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 107460370 = 1 ∧ iter 149 967143329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107460370 ↔ P 967143329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 4308128. -/
theorem cell5_meet : iter 30 107460370 = iter 30 967143329 := by
  decide +kernel
/-- Cell 6 at j = 2915: u = 99 + 2915*128 = 373219, B = 214974226, arrivals 115/123. -/
theorem cell6_arrivals :
    iter 115 214974226 = 1 ∧ iter 123 1934768033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214974226 ↔ P 1934768033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 214974226 = iter 122 1934768033 := by
  decide +kernel
/-- Cell 7 at j = 2915: u = 35 + 2915*256 = 746275, B = 429854482, arrivals 113/132. -/
theorem cell7_arrivals :
    iter 113 429854482 = 1 ∧ iter 132 3868690337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429854482 ↔ P 3868690337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 429854482 ≠ iter k 3868690337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2915: u = 419 + 2915*512 = 1492899, B = 859909906, arrivals 106/114. -/
theorem cell8_arrivals :
    iter 106 859909906 = 1 ∧ iter 114 7739189153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859909906 ↔ P 7739189153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 859909906 = iter 113 7739189153 := by
  decide +kernel
/-- Cell 9 at j = 2915: u = 675 + 2915*1024 = 2985635, B = 1719725842, arrivals 115/145. -/
theorem cell9_arrivals :
    iter 115 1719725842 = 1 ∧ iter 145 15477532577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1719725842 ↔ P 15477532577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1719725842 = iter 144 15477532577 := by
  decide +kernel
/-- Cell 10 at j = 2915: u = 163 + 2915*2048 = 5970083, B = 3438767890, arrivals 146/146. -/
theorem cell10_arrivals :
    iter 146 3438767890 = 1 ∧ iter 146 30948911009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3438767890 ↔ P 30948911009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 8178797. -/
theorem cell10_meet : iter 42 3438767890 = iter 42 30948911009 := by
  decide +kernel
/-- Cell 11 at j = 2915: u = 1187 + 2915*4096 = 11941027, B = 6878031634, arrivals 155/109. -/
theorem cell11_arrivals :
    iter 155 6878031634 = 1 ∧ iter 109 61902284705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6878031634 ↔ P 61902284705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 6878031634 = iter 154 61902284705 := by
  decide +kernel
/-- Cell 12 at j = 2915: u = 7331 + 2915*8192 = 23887011, B = 13758918418, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 13758918418 = 1 ∧ iter 118 123830265761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13758918418 ↔ P 123830265761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 344. -/
theorem cell12_meet : iter 95 13758918418 = iter 95 123830265761 := by
  decide +kernel
/-- Cell 13 at j = 2915: u = 3235 + 2915*16384 = 47762595, B = 27511254802, arrivals 138/176. -/
theorem cell13_arrivals :
    iter 138 27511254802 = 1 ∧ iter 176 247601293217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27511254802 ↔ P 247601293217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27511254802 = iter 175 247601293217 := by
  decide +kernel
/-- Cell 14 at j = 2915: u = 11427 + 2915*32768 = 95530147, B = 55025364754, arrivals 120/112. -/
theorem cell14_arrivals :
    iter 120 55025364754 = 1 ∧ iter 112 495228282785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55025364754 ↔ P 495228282785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 2. -/
theorem cell14_meet : iter 119 55025364754 = iter 119 495228282785 := by
  decide +kernel
/-- Cell 16 at j = 2915: u = 27811 + 2915*131072 = 382102691, B = 220091150098, arrivals 263/263. -/
theorem cell16_arrivals :
    iter 263 220091150098 = 1 ∧ iter 263 1980820350881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220091150098 ↔ P 1980820350881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 653595446. -/
theorem cell16_meet : iter 29 220091150098 = iter 29 1980820350881 := by
  decide +kernel
/-- Cell 17 at j = 2915: u = 224419 + 2915*262144 = 764374179, B = 440279527186, arrivals 199/264. -/
theorem cell17_arrivals :
    iter 199 440279527186 = 1 ∧ iter 264 3962515744673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440279527186 ↔ P 3962515744673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 440279527186 ≠ iter k 3962515744673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2915: u = 93347 + 2915*524288 = 1528392867, B = 880354291474, arrivals 260/260. -/
theorem cell18_arrivals :
    iter 260 880354291474 = 1 ∧ iter 260 7923188623265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880354291474 ↔ P 7923188623265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 5348. -/
theorem cell18_meet : iter 227 880354291474 = iter 227 7923188623265 := by
  decide +kernel
/-- Cell 28 at j = 2915: u = 409824419 + 2915*452984832 = 1320860609699, B = 760815711186706, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 760815711186706 = 1 ∧ iter 205 6847341400680353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760815711186706 ↔ P 6847341400680353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 37698560417. -/
theorem cell28_meet : iter 46 760815711186706 = iter 46 6847341400680353 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2915: [1, 7, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6716818 ≠ iter k 60451361 ∧
    iter k 429854482 ≠ iter k 3868690337 ∧
    iter k 440279527186 ≠ iter k 3962515744673 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2915
