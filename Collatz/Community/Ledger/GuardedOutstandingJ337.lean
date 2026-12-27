set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 337.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 337, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 337 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 337.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ337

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










/-- Cell 0 at j = 337: u = 0 + 337*2 = 674, B = 388306, arrivals 171/117. -/
theorem cell0_arrivals :
    iter 171 388306 = 1 ∧ iter 117 3494753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388306 ↔ P 3494753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 388306 = iter 170 3494753 := by
  decide +kernel
/-- Cell 1 at j = 337: u = 1 + 337*4 = 1349, B = 777106, arrivals 126/53. -/
theorem cell1_arrivals :
    iter 126 777106 = 1 ∧ iter 53 6993953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777106 ↔ P 6993953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 777106 ≠ iter k 6993953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 337: u = 7 + 337*8 = 2703, B = 1557010, arrivals 146/146. -/
theorem cell2_arrivals :
    iter 146 1557010 = 1 ∧ iter 146 14013089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1557010 ↔ P 14013089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 49997. -/
theorem cell2_meet : iter 43 1557010 = iter 43 14013089 := by
  decide +kernel
/-- Cell 3 at j = 337: u = 11 + 337*16 = 5403, B = 3112210, arrivals 104/128. -/
theorem cell3_arrivals :
    iter 104 3112210 = 1 ∧ iter 128 28009889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3112210 ↔ P 28009889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 3112210 = iter 127 28009889 := by
  decide +kernel
/-- Cell 4 at j = 337: u = 19 + 337*32 = 10803, B = 6222610, arrivals 129/105. -/
theorem cell4_arrivals :
    iter 129 6222610 = 1 ∧ iter 105 56003489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6222610 ↔ P 56003489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 6222610 = iter 128 56003489 := by
  decide +kernel
/-- Cell 5 at j = 337: u = 3 + 337*64 = 21571, B = 12424978, arrivals 122/195. -/
theorem cell5_arrivals :
    iter 122 12424978 = 1 ∧ iter 195 111824801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12424978 ↔ P 111824801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 12424978 ≠ iter k 111824801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 337: u = 99 + 337*128 = 43235, B = 24903442, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 24903442 = 1 ∧ iter 177 224130977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24903442 ↔ P 224130977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 3155402. -/
theorem cell6_meet : iter 22 24903442 = iter 22 224130977 := by
  decide +kernel
/-- Cell 7 at j = 337: u = 35 + 337*256 = 86307, B = 49712914, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 49712914 = 1 ∧ iter 178 447416225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49712914 ↔ P 447416225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 7465358. -/
theorem cell7_meet : iter 17 49712914 = iter 17 447416225 := by
  decide +kernel
/-- Cell 8 at j = 337: u = 419 + 337*512 = 172963, B = 99626770, arrivals 141/109. -/
theorem cell8_arrivals :
    iter 141 99626770 = 1 ∧ iter 109 896640929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99626770 ↔ P 896640929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 99626770 = iter 140 896640929 := by
  decide +kernel
/-- Cell 9 at j = 337: u = 675 + 337*1024 = 345763, B = 199159570, arrivals 115/134. -/
theorem cell9_arrivals :
    iter 115 199159570 = 1 ∧ iter 134 1792436129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199159570 ↔ P 1792436129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 199159570 ≠ iter k 1792436129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 337: u = 163 + 337*2048 = 690339, B = 397635346, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 397635346 = 1 ∧ iter 173 3578718113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397635346 ↔ P 3578718113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 32, value 1328447. -/
theorem cell10_meet : iter 32 397635346 = iter 32 3578718113 := by
  decide +kernel
/-- Cell 11 at j = 337: u = 1187 + 337*4096 = 1381539, B = 795766546, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 795766546 = 1 ∧ iter 136 7161898913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795766546 ↔ P 7161898913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 53835617. -/
theorem cell11_meet : iter 34 795766546 = iter 34 7161898913 := by
  decide +kernel
/-- Cell 12 at j = 337: u = 7331 + 337*8192 = 2768035, B = 1594388242, arrivals 91/186. -/
theorem cell12_arrivals :
    iter 91 1594388242 = 1 ∧ iter 186 14349494177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1594388242 ↔ P 14349494177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1594388242 ≠ iter k 14349494177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 337: u = 3235 + 337*16384 = 5524643, B = 3182194450, arrivals 176/198. -/
theorem cell13_arrivals :
    iter 176 3182194450 = 1 ∧ iter 198 28639750049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3182194450 ↔ P 28639750049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 3182194450 = iter 197 28639750049 := by
  decide +kernel
/-- Cell 14 at j = 337: u = 11427 + 337*32768 = 11054243, B = 6367244050, arrivals 199/120. -/
theorem cell14_arrivals :
    iter 199 6367244050 = 1 ∧ iter 120 57305196449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6367244050 ↔ P 57305196449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6367244050 ≠ iter k 57305196449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 337: u = 27811 + 337*131072 = 44199075, B = 25458667282, arrivals 225/179. -/
theorem cell16_arrivals :
    iter 225 25458667282 = 1 ∧ iter 179 229128005537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25458667282 ↔ P 229128005537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 224, value 2. -/
theorem cell16_meet : iter 224 25458667282 = iter 224 229128005537 := by
  decide +kernel
/-- Cell 17 at j = 337: u = 224419 + 337*262144 = 88566947, B = 51014561554, arrivals 161/199. -/
theorem cell17_arrivals :
    iter 161 51014561554 = 1 ∧ iter 199 459131053985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51014561554 ↔ P 459131053985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 51014561554 = iter 198 459131053985 := by
  decide +kernel
/-- Cell 18 at j = 337: u = 93347 + 337*524288 = 176778403, B = 101824360210, arrivals 227/181. -/
theorem cell18_arrivals :
    iter 227 101824360210 = 1 ∧ iter 181 916419241889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101824360210 ↔ P 916419241889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 101824360210 = iter 226 916419241889 := by
  decide +kernel
/-- Cell 28 at j = 337: u = 409824419 + 337*452984832 = 153065712803, B = 88165850574610, arrivals 297/316. -/
theorem cell28_arrivals :
    iter 297 88165850574610 = 1 ∧ iter 316 793492655171489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88165850574610 ↔ P 793492655171489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 88165850574610 ≠ iter k 793492655171489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 337: [1, 5, 9, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 777106 ≠ iter k 6993953 ∧
    iter k 12424978 ≠ iter k 111824801 ∧
    iter k 199159570 ≠ iter k 1792436129 ∧
    iter k 1594388242 ≠ iter k 14349494177 ∧
    iter k 6367244050 ≠ iter k 57305196449 ∧
    iter k 88165850574610 ≠ iter k 793492655171489 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ337
