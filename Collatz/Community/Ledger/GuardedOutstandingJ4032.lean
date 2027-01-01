set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4032.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4032, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4032 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4032.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4032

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










/-- Cell 0 at j = 4032: u = 0 + 4032*2 = 8064, B = 4644946, arrivals 127/89. -/
theorem cell0_arrivals :
    iter 127 4644946 = 1 ∧ iter 89 41804513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4644946 ↔ P 41804513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4644946 = iter 126 41804513 := by
  decide +kernel
/-- Cell 1 at j = 4032: u = 1 + 4032*4 = 16129, B = 9290386, arrivals 90/109. -/
theorem cell1_arrivals :
    iter 90 9290386 = 1 ∧ iter 109 83613473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9290386 ↔ P 83613473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9290386 ≠ iter k 83613473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4032: u = 7 + 4032*8 = 32263, B = 18583570, arrivals 91/167. -/
theorem cell2_arrivals :
    iter 91 18583570 = 1 ∧ iter 167 167252129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18583570 ↔ P 167252129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18583570 = iter 166 167252129 := by
  decide +kernel
/-- Cell 3 at j = 4032: u = 11 + 4032*16 = 64523, B = 37165330, arrivals 111/92. -/
theorem cell3_arrivals :
    iter 111 37165330 = 1 ∧ iter 92 334487969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37165330 ↔ P 334487969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37165330 ≠ iter k 334487969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4032: u = 19 + 4032*32 = 129043, B = 74328850, arrivals 150/115. -/
theorem cell4_arrivals :
    iter 150 74328850 = 1 ∧ iter 115 668959649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74328850 ↔ P 668959649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74328850 ≠ iter k 668959649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4032: u = 3 + 4032*64 = 258051, B = 148637458, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 148637458 = 1 ∧ iter 132 1337737121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148637458 ↔ P 1337737121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 16740596. -/
theorem cell5_meet : iter 19 148637458 = iter 19 1337737121 := by
  decide +kernel
/-- Cell 6 at j = 4032: u = 99 + 4032*128 = 516195, B = 297328402, arrivals 152/117. -/
theorem cell6_arrivals :
    iter 152 297328402 = 1 ∧ iter 117 2675955617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297328402 ↔ P 2675955617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297328402 ≠ iter k 2675955617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4032: u = 35 + 4032*256 = 1032227, B = 594562834, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 594562834 = 1 ∧ iter 134 5351065505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594562834 ↔ P 5351065505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59523419. -/
theorem cell7_meet : iter 16 594562834 = iter 16 5351065505 := by
  decide +kernel
/-- Cell 8 at j = 4032: u = 419 + 4032*512 = 2064803, B = 1189326610, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1189326610 = 1 ∧ iter 173 10703939489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189326610 ↔ P 10703939489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 89300216. -/
theorem cell8_meet : iter 18 1189326610 = iter 18 10703939489 := by
  decide +kernel
/-- Cell 9 at j = 4032: u = 675 + 4032*1024 = 4129443, B = 2378559250, arrivals 174/128. -/
theorem cell9_arrivals :
    iter 174 2378559250 = 1 ∧ iter 128 21407033249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2378559250 ↔ P 21407033249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2378559250 = iter 173 21407033249 := by
  decide +kernel
/-- Cell 10 at j = 4032: u = 163 + 4032*2048 = 8257699, B = 4756434706, arrivals 118/132. -/
theorem cell10_arrivals :
    iter 118 4756434706 = 1 ∧ iter 132 42807912353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4756434706 ↔ P 42807912353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4756434706 = iter 131 42807912353 := by
  decide +kernel
/-- Cell 11 at j = 4032: u = 1187 + 4032*4096 = 16516259, B = 9513365266, arrivals 130/122. -/
theorem cell11_arrivals :
    iter 130 9513365266 = 1 ∧ iter 122 85620287393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9513365266 ↔ P 85620287393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 9513365266 = iter 129 85620287393 := by
  decide +kernel
/-- Cell 12 at j = 4032: u = 7331 + 4032*8192 = 33037475, B = 19029585682, arrivals 123/177. -/
theorem cell12_arrivals :
    iter 123 19029585682 = 1 ∧ iter 177 171266271137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19029585682 ↔ P 171266271137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 19029585682 = iter 176 171266271137 := by
  decide +kernel
/-- Cell 13 at j = 4032: u = 3235 + 4032*16384 = 66063523, B = 38052589330, arrivals 262/197. -/
theorem cell13_arrivals :
    iter 262 38052589330 = 1 ∧ iter 197 342473303969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38052589330 ↔ P 342473303969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38052589330 ≠ iter k 342473303969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4032: u = 11427 + 4032*32768 = 132132003, B = 76108033810, arrivals 133/198. -/
theorem cell14_arrivals :
    iter 133 76108033810 = 1 ∧ iter 198 684972304289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76108033810 ↔ P 684972304289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76108033810 ≠ iter k 684972304289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4032: u = 27811 + 4032*131072 = 528510115, B = 304421826322, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 304421826322 = 1 ∧ iter 138 2739796436897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304421826322 ↔ P 2739796436897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 434914292. -/
theorem cell16_meet : iter 57 304421826322 = iter 57 2739796436897 := by
  decide +kernel
/-- Cell 17 at j = 4032: u = 224419 + 4032*262144 = 1057189027, B = 608940879634, arrivals 201/106. -/
theorem cell17_arrivals :
    iter 201 608940879634 = 1 ∧ iter 106 5480467916705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608940879634 ↔ P 5480467916705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 608940879634 ≠ iter k 5480467916705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4032: u = 93347 + 4032*524288 = 2114022563, B = 1217676996370, arrivals 126/202. -/
theorem cell18_arrivals :
    iter 126 1217676996370 = 1 ∧ iter 202 10959092967329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217676996370 ↔ P 10959092967329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1217676996370 = iter 201 10959092967329 := by
  decide +kernel
/-- Cell 28 at j = 4032: u = 409824419 + 4032*452984832 = 1826844667043, B = 1052262528216850, arrivals 196/280. -/
theorem cell28_arrivals :
    iter 196 1052262528216850 = 1 ∧ iter 280 9470362753951649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052262528216850 ↔ P 9470362753951649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 1052262528216850 = iter 279 9470362753951649 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4032: [1, 3, 4, 6, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9290386 ≠ iter k 83613473 ∧
    iter k 37165330 ≠ iter k 334487969 ∧
    iter k 74328850 ≠ iter k 668959649 ∧
    iter k 297328402 ≠ iter k 2675955617 ∧
    iter k 38052589330 ≠ iter k 342473303969 ∧
    iter k 76108033810 ≠ iter k 684972304289 ∧
    iter k 608940879634 ≠ iter k 5480467916705 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4032
