set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1588.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1588, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1588 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1588.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1588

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










/-- Cell 0 at j = 1588: u = 0 + 1588*2 = 3176, B = 1829458, arrivals 170/170. -/
theorem cell0_arrivals :
    iter 170 1829458 = 1 ∧ iter 170 16465121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1829458 ↔ P 16465121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 299. -/
theorem cell0_meet : iter 95 1829458 = iter 95 16465121 := by
  decide +kernel
/-- Cell 1 at j = 1588: u = 1 + 1588*4 = 6353, B = 3659410, arrivals 44/95. -/
theorem cell1_arrivals :
    iter 44 3659410 = 1 ∧ iter 95 32934689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3659410 ↔ P 32934689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3659410 ≠ iter k 32934689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1588: u = 7 + 1588*8 = 12711, B = 7321618, arrivals 161/134. -/
theorem cell2_arrivals :
    iter 161 7321618 = 1 ∧ iter 134 65894561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7321618 ↔ P 65894561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7321618 ≠ iter k 65894561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1588: u = 11 + 1588*16 = 25419, B = 14641426, arrivals 97/154. -/
theorem cell3_arrivals :
    iter 97 14641426 = 1 ∧ iter 154 131772833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14641426 ↔ P 131772833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14641426 ≠ iter k 131772833 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1588: u = 19 + 1588*32 = 50835, B = 29281042, arrivals 144/155. -/
theorem cell4_arrivals :
    iter 144 29281042 = 1 ∧ iter 155 263529377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29281042 ↔ P 263529377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29281042 ≠ iter k 263529377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1588: u = 3 + 1588*64 = 101635, B = 58541842, arrivals 156/145. -/
theorem cell5_arrivals :
    iter 156 58541842 = 1 ∧ iter 145 526876577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58541842 ↔ P 526876577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58541842 ≠ iter k 526876577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1588: u = 99 + 1588*128 = 203363, B = 117137170, arrivals 138/165. -/
theorem cell6_arrivals :
    iter 138 117137170 = 1 ∧ iter 165 1054234529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117137170 ↔ P 1054234529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 117137170 ≠ iter k 1054234529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1588: u = 35 + 1588*256 = 406563, B = 234180370, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 234180370 = 1 ∧ iter 139 2107623329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234180370 ↔ P 2107623329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23444480. -/
theorem cell7_meet : iter 16 234180370 = iter 16 2107623329 := by
  decide +kernel
/-- Cell 8 at j = 1588: u = 419 + 1588*512 = 813475, B = 468561682, arrivals 205/148. -/
theorem cell8_arrivals :
    iter 205 468561682 = 1 ∧ iter 148 4217055137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468561682 ↔ P 4217055137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 468561682 ≠ iter k 4217055137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1588: u = 675 + 1588*1024 = 1626787, B = 937029394, arrivals 160/168. -/
theorem cell9_arrivals :
    iter 160 937029394 = 1 ∧ iter 168 8433264545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937029394 ↔ P 8433264545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 937029394 = iter 167 8433264545 := by
  decide +kernel
/-- Cell 10 at j = 1588: u = 163 + 1588*2048 = 3252387, B = 1873374994, arrivals 180/253. -/
theorem cell10_arrivals :
    iter 180 1873374994 = 1 ∧ iter 253 16860374945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1873374994 ↔ P 16860374945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1873374994 ≠ iter k 16860374945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1588: u = 1187 + 1588*4096 = 6505635, B = 3747245842, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 3747245842 = 1 ∧ iter 124 33725212577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3747245842 ↔ P 33725212577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 39566360. -/
theorem cell11_meet : iter 24 3747245842 = iter 24 33725212577 := by
  decide +kernel
/-- Cell 12 at j = 1588: u = 7331 + 1588*8192 = 13016227, B = 7497346834, arrivals 125/239. -/
theorem cell12_arrivals :
    iter 125 7497346834 = 1 ∧ iter 239 67476121505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7497346834 ↔ P 67476121505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 238, value 2. -/
theorem cell12_meet : iter 238 7497346834 = iter 238 67476121505 := by
  decide +kernel
/-- Cell 13 at j = 1588: u = 3235 + 1588*16384 = 26021027, B = 14988111634, arrivals 126/172. -/
theorem cell13_arrivals :
    iter 126 14988111634 = 1 ∧ iter 172 134893004705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14988111634 ↔ P 134893004705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 14988111634 = iter 171 134893004705 := by
  decide +kernel
/-- Cell 14 at j = 1588: u = 11427 + 1588*32768 = 52047011, B = 29979078418, arrivals 108/127. -/
theorem cell14_arrivals :
    iter 108 29979078418 = 1 ∧ iter 127 269811705761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29979078418 ↔ P 269811705761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29979078418 ≠ iter k 269811705761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1588: u = 27811 + 1588*131072 = 208170147, B = 119906004754, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 119906004754 = 1 ∧ iter 194 1079154042785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119906004754 ↔ P 1079154042785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 99, value 135812. -/
theorem cell16_meet : iter 99 119906004754 = iter 99 1079154042785 := by
  decide +kernel
/-- Cell 17 at j = 1588: u = 224419 + 1588*262144 = 416509091, B = 239909236498, arrivals 157/176. -/
theorem cell17_arrivals :
    iter 157 239909236498 = 1 ∧ iter 176 2159183128481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239909236498 ↔ P 2159183128481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 239909236498 ≠ iter k 2159183128481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1588: u = 93347 + 1588*524288 = 832662691, B = 479613710098, arrivals 177/215. -/
theorem cell18_arrivals :
    iter 177 479613710098 = 1 ∧ iter 215 4316523390881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479613710098 ↔ P 4316523390881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 479613710098 = iter 214 4316523390881 := by
  decide +kernel
/-- Cell 28 at j = 1588: u = 409824419 + 1588*452984832 = 719749737635, B = 414575848877842, arrivals 174/220. -/
theorem cell28_arrivals :
    iter 174 414575848877842 = 1 ∧ iter 220 3731182639900577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414575848877842 ↔ P 3731182639900577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 414575848877842 = iter 219 3731182639900577 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1588: [1, 2, 3, 4, 5, 6, 8, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3659410 ≠ iter k 32934689 ∧
    iter k 7321618 ≠ iter k 65894561 ∧
    iter k 14641426 ≠ iter k 131772833 ∧
    iter k 29281042 ≠ iter k 263529377 ∧
    iter k 58541842 ≠ iter k 526876577 ∧
    iter k 117137170 ≠ iter k 1054234529 ∧
    iter k 468561682 ≠ iter k 4217055137 ∧
    iter k 1873374994 ≠ iter k 16860374945 ∧
    iter k 29979078418 ≠ iter k 269811705761 ∧
    iter k 239909236498 ≠ iter k 2159183128481 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1588
