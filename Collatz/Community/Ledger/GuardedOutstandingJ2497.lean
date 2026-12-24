set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2497.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2497, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2497 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2497.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2497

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










/-- Cell 0 at j = 2497: u = 0 + 2497*2 = 4994, B = 2876626, arrivals 177/158. -/
theorem cell0_arrivals :
    iter 177 2876626 = 1 ∧ iter 158 25889633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2876626 ↔ P 25889633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2876626 ≠ iter k 25889633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2497: u = 1 + 2497*4 = 9989, B = 5753746, arrivals 113/178. -/
theorem cell1_arrivals :
    iter 113 5753746 = 1 ∧ iter 178 51783713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5753746 ↔ P 51783713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5753746 ≠ iter k 51783713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2497: u = 7 + 2497*8 = 19983, B = 11510290, arrivals 152/152. -/
theorem cell2_arrivals :
    iter 152 11510290 = 1 ∧ iter 152 103592609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11510290 ↔ P 103592609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 9377. -/
theorem cell2_meet : iter 80 11510290 = iter 80 103592609 := by
  decide +kernel
/-- Cell 3 at j = 2497: u = 11 + 2497*16 = 39963, B = 23018770, arrivals 153/180. -/
theorem cell3_arrivals :
    iter 153 23018770 = 1 ∧ iter 180 207168929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23018770 ↔ P 207168929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23018770 ≠ iter k 207168929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2497: u = 19 + 2497*32 = 79923, B = 46035730, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 46035730 = 1 ∧ iter 135 414321569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46035730 ↔ P 414321569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 41060. -/
theorem cell4_meet : iter 45 46035730 = iter 45 414321569 := by
  decide +kernel
/-- Cell 5 at j = 2497: u = 3 + 2497*64 = 159811, B = 92051218, arrivals 163/209. -/
theorem cell5_arrivals :
    iter 163 92051218 = 1 ∧ iter 209 828460961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92051218 ↔ P 828460961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 92051218 = iter 208 828460961 := by
  decide +kernel
/-- Cell 6 at j = 2497: u = 99 + 2497*128 = 319715, B = 184155922, arrivals 145/229. -/
theorem cell6_arrivals :
    iter 145 184155922 = 1 ∧ iter 229 1657403297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184155922 ↔ P 1657403297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 228, value 2. -/
theorem cell6_meet : iter 228 184155922 = iter 228 1657403297 := by
  decide +kernel
/-- Cell 7 at j = 2497: u = 35 + 2497*256 = 639267, B = 368217874, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 368217874 = 1 ∧ iter 89 3313960865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368217874 ↔ P 3313960865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 55295048. -/
theorem cell7_meet : iter 17 368217874 = iter 17 3313960865 := by
  decide +kernel
/-- Cell 8 at j = 2497: u = 419 + 2497*512 = 1278883, B = 736636690, arrivals 277/93. -/
theorem cell8_arrivals :
    iter 277 736636690 = 1 ∧ iter 93 6629730209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736636690 ↔ P 6629730209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 276, value 2. -/
theorem cell8_meet : iter 276 736636690 = iter 276 6629730209 := by
  decide +kernel
/-- Cell 9 at j = 2497: u = 675 + 2497*1024 = 2557603, B = 1473179410, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1473179410 = 1 ∧ iter 186 13258614689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1473179410 ↔ P 13258614689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 209992277. -/
theorem cell9_meet : iter 25 1473179410 = iter 25 13258614689 := by
  decide +kernel
/-- Cell 10 at j = 2497: u = 163 + 2497*2048 = 5114019, B = 2945675026, arrivals 187/228. -/
theorem cell10_arrivals :
    iter 187 2945675026 = 1 ∧ iter 228 26511075233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2945675026 ↔ P 26511075233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2945675026 ≠ iter k 26511075233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2497: u = 1187 + 2497*4096 = 10228899, B = 5891845906, arrivals 169/188. -/
theorem cell11_arrivals :
    iter 169 5891845906 = 1 ∧ iter 188 53026613153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5891845906 ↔ P 53026613153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5891845906 ≠ iter k 53026613153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2497: u = 7331 + 2497*8192 = 20462755, B = 11786546962, arrivals 162/146. -/
theorem cell12_arrivals :
    iter 162 11786546962 = 1 ∧ iter 146 106078922657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11786546962 ↔ P 106078922657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11786546962 = iter 161 106078922657 := by
  decide +kernel
/-- Cell 13 at j = 2497: u = 3235 + 2497*16384 = 40914083, B = 23566511890, arrivals 190/179. -/
theorem cell13_arrivals :
    iter 190 23566511890 = 1 ∧ iter 179 212098607009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23566511890 ↔ P 212098607009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23566511890 ≠ iter k 212098607009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2497: u = 11427 + 2497*32768 = 81833123, B = 47135878930, arrivals 172/248. -/
theorem cell14_arrivals :
    iter 172 47135878930 = 1 ∧ iter 248 424222910369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47135878930 ↔ P 424222910369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 247, value 2. -/
theorem cell14_meet : iter 247 47135878930 = iter 247 424222910369 := by
  decide +kernel
/-- Cell 16 at j = 2497: u = 27811 + 2497*131072 = 327314595, B = 188533206802, arrivals 174/150. -/
theorem cell16_arrivals :
    iter 174 188533206802 = 1 ∧ iter 150 1696798861217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188533206802 ↔ P 1696798861217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 188533206802 = iter 173 1696798861217 := by
  decide +kernel
/-- Cell 17 at j = 2497: u = 224419 + 2497*262144 = 654797987, B = 377163640594, arrivals 183/324. -/
theorem cell17_arrivals :
    iter 183 377163640594 = 1 ∧ iter 324 3394472765345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377163640594 ↔ P 3394472765345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 377163640594 ≠ iter k 3394472765345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2497: u = 93347 + 2497*524288 = 1309240483, B = 754122518290, arrivals 222/152. -/
theorem cell18_arrivals :
    iter 222 754122518290 = 1 ∧ iter 152 6787102664609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754122518290 ↔ P 6787102664609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 754122518290 = iter 221 6787102664609 := by
  decide +kernel
/-- Cell 28 at j = 2497: u = 409824419 + 2497*452984832 = 1131512949923, B = 651751459155730, arrivals 108/273. -/
theorem cell28_arrivals :
    iter 108 651751459155730 = 1 ∧ iter 273 5865763132401569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651751459155730 ↔ P 5865763132401569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 651751459155730 ≠ iter k 5865763132401569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2497: [0, 1, 3, 10, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2876626 ≠ iter k 25889633 ∧
    iter k 5753746 ≠ iter k 51783713 ∧
    iter k 23018770 ≠ iter k 207168929 ∧
    iter k 2945675026 ≠ iter k 26511075233 ∧
    iter k 5891845906 ≠ iter k 53026613153 ∧
    iter k 23566511890 ≠ iter k 212098607009 ∧
    iter k 377163640594 ≠ iter k 3394472765345 ∧
    iter k 651751459155730 ≠ iter k 5865763132401569 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2497
