set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1472.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1472, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1472 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1472.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1472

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










/-- Cell 0 at j = 1472: u = 0 + 1472*2 = 2944, B = 1695826, arrivals 143/105. -/
theorem cell0_arrivals :
    iter 143 1695826 = 1 ∧ iter 105 15262433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1695826 ↔ P 15262433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1695826 = iter 142 15262433 := by
  decide +kernel
/-- Cell 1 at j = 1472: u = 1 + 1472*4 = 5889, B = 3392146, arrivals 90/163. -/
theorem cell1_arrivals :
    iter 90 3392146 = 1 ∧ iter 163 30529313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3392146 ↔ P 30529313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3392146 ≠ iter k 30529313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1472: u = 7 + 1472*8 = 11783, B = 6787090, arrivals 145/110. -/
theorem cell2_arrivals :
    iter 145 6787090 = 1 ∧ iter 110 61083809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6787090 ↔ P 61083809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6787090 ≠ iter k 61083809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1472: u = 11 + 1472*16 = 23563, B = 13572370, arrivals 89/146. -/
theorem cell3_arrivals :
    iter 89 13572370 = 1 ∧ iter 146 122151329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13572370 ↔ P 122151329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13572370 ≠ iter k 122151329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1472: u = 19 + 1472*32 = 47123, B = 27142930, arrivals 147/185. -/
theorem cell4_arrivals :
    iter 147 27142930 = 1 ∧ iter 185 244286369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27142930 ↔ P 244286369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 184, value 2. -/
theorem cell4_meet : iter 184 27142930 = iter 184 244286369 := by
  decide +kernel
/-- Cell 5 at j = 1472: u = 3 + 1472*64 = 94211, B = 54265618, arrivals 91/91. -/
theorem cell5_arrivals :
    iter 91 54265618 = 1 ∧ iter 91 488390561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54265618 ↔ P 488390561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 6111776. -/
theorem cell5_meet : iter 19 54265618 = iter 19 488390561 := by
  decide +kernel
/-- Cell 6 at j = 1472: u = 99 + 1472*128 = 188515, B = 108584722, arrivals 111/176. -/
theorem cell6_arrivals :
    iter 111 108584722 = 1 ∧ iter 176 977262497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108584722 ↔ P 977262497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108584722 ≠ iter k 977262497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1472: u = 35 + 1472*256 = 376867, B = 217075474, arrivals 215/215. -/
theorem cell7_arrivals :
    iter 215 217075474 = 1 ∧ iter 215 1953679265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217075474 ↔ P 1953679265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21732059. -/
theorem cell7_meet : iter 16 217075474 = iter 16 1953679265 := by
  decide +kernel
/-- Cell 8 at j = 1472: u = 419 + 1472*512 = 754083, B = 434351890, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 434351890 = 1 ∧ iter 151 3909167009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434351890 ↔ P 3909167009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 32613176. -/
theorem cell8_meet : iter 18 434351890 = iter 18 3909167009 := by
  decide +kernel
/-- Cell 9 at j = 1472: u = 675 + 1472*1024 = 1508003, B = 868609810, arrivals 98/144. -/
theorem cell9_arrivals :
    iter 98 868609810 = 1 ∧ iter 144 7817488289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868609810 ↔ P 7817488289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 868609810 = iter 143 7817488289 := by
  decide +kernel
/-- Cell 10 at j = 1472: u = 163 + 1472*2048 = 3014819, B = 1736535826, arrivals 107/153. -/
theorem cell10_arrivals :
    iter 107 1736535826 = 1 ∧ iter 153 15628822433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1736535826 ↔ P 15628822433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 1736535826 = iter 152 15628822433 := by
  decide +kernel
/-- Cell 11 at j = 1472: u = 1187 + 1472*4096 = 6030499, B = 3473567506, arrivals 116/173. -/
theorem cell11_arrivals :
    iter 116 3473567506 = 1 ∧ iter 173 31262107553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3473567506 ↔ P 31262107553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3473567506 ≠ iter k 31262107553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1472: u = 7331 + 1472*8192 = 12065955, B = 6949990162, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 6949990162 = 1 ∧ iter 155 62549911457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6949990162 ↔ P 62549911457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 101. -/
theorem cell12_meet : iter 137 6949990162 = iter 137 62549911457 := by
  decide +kernel
/-- Cell 13 at j = 1472: u = 3235 + 1472*16384 = 24120483, B = 13893398290, arrivals 194/194. -/
theorem cell13_arrivals :
    iter 194 13893398290 = 1 ∧ iter 194 125040584609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13893398290 ↔ P 125040584609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 176834. -/
theorem cell13_meet : iter 86 13893398290 = iter 86 125040584609 := by
  decide +kernel
/-- Cell 14 at j = 1472: u = 11427 + 1472*32768 = 48245923, B = 27789651730, arrivals 122/222. -/
theorem cell14_arrivals :
    iter 122 27789651730 = 1 ∧ iter 222 250106865569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27789651730 ↔ P 250106865569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 27789651730 = iter 221 250106865569 := by
  decide +kernel
/-- Cell 16 at j = 1472: u = 27811 + 1472*131072 = 192965795, B = 111148298002, arrivals 105/235. -/
theorem cell16_arrivals :
    iter 105 111148298002 = 1 ∧ iter 235 1000334682017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111148298002 ↔ P 1000334682017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 111148298002 = iter 234 1000334682017 := by
  decide +kernel
/-- Cell 17 at j = 1472: u = 224419 + 1472*262144 = 386100387, B = 222393822994, arrivals 122/187. -/
theorem cell17_arrivals :
    iter 122 222393822994 = 1 ∧ iter 187 2001544406945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222393822994 ↔ P 2001544406945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 222393822994 ≠ iter k 2001544406945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1472: u = 93347 + 1472*524288 = 771845283, B = 444582883090, arrivals 123/161. -/
theorem cell18_arrivals :
    iter 123 444582883090 = 1 ∧ iter 161 4001245947809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444582883090 ↔ P 4001245947809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 160, value 2. -/
theorem cell18_meet : iter 160 444582883090 = iter 160 4001245947809 := by
  decide +kernel
/-- Cell 28 at j = 1472: u = 409824419 + 1472*452984832 = 667203497123, B = 384309214342930, arrivals 231/166. -/
theorem cell28_arrivals :
    iter 231 384309214342930 = 1 ∧ iter 166 3458782929086369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384309214342930 ↔ P 3458782929086369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 384309214342930 ≠ iter k 3458782929086369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1472: [1, 2, 3, 6, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3392146 ≠ iter k 30529313 ∧
    iter k 6787090 ≠ iter k 61083809 ∧
    iter k 13572370 ≠ iter k 122151329 ∧
    iter k 108584722 ≠ iter k 977262497 ∧
    iter k 3473567506 ≠ iter k 31262107553 ∧
    iter k 222393822994 ≠ iter k 2001544406945 ∧
    iter k 384309214342930 ≠ iter k 3458782929086369 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1472
