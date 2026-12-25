set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 454.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 454, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 454 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 454.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ454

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










/-- Cell 0 at j = 454: u = 0 + 454*2 = 908, B = 523090, arrivals 108/70. -/
theorem cell0_arrivals :
    iter 108 523090 = 1 ∧ iter 70 4707809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523090 ↔ P 4707809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 523090 = iter 107 4707809 := by
  decide +kernel
/-- Cell 1 at j = 454: u = 1 + 454*4 = 1817, B = 1046674, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 1046674 = 1 ∧ iter 147 9420065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046674 ↔ P 9420065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 7571. -/
theorem cell1_meet : iter 61 1046674 = iter 61 9420065 := by
  decide +kernel
/-- Cell 2 at j = 454: u = 7 + 454*8 = 3639, B = 2096146, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 2096146 = 1 ∧ iter 91 18865313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2096146 ↔ P 18865313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 35453. -/
theorem cell2_meet : iter 36 2096146 = iter 36 18865313 := by
  decide +kernel
/-- Cell 3 at j = 454: u = 11 + 454*16 = 7275, B = 4190482, arrivals 119/119. -/
theorem cell3_arrivals :
    iter 119 4190482 = 1 ∧ iter 119 37714337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4190482 ↔ P 37714337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 269102. -/
theorem cell3_meet : iter 42 4190482 = iter 42 37714337 := by
  decide +kernel
/-- Cell 4 at j = 454: u = 19 + 454*32 = 14547, B = 8379154, arrivals 93/120. -/
theorem cell4_arrivals :
    iter 93 8379154 = 1 ∧ iter 120 75412385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8379154 ↔ P 75412385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8379154 ≠ iter k 75412385 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 454: u = 3 + 454*64 = 29059, B = 16738066, arrivals 94/151. -/
theorem cell5_arrivals :
    iter 94 16738066 = 1 ∧ iter 151 150642593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16738066 ↔ P 150642593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16738066 ≠ iter k 150642593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 454: u = 99 + 454*128 = 58211, B = 33529618, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 33529618 = 1 ∧ iter 95 301766561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33529618 ↔ P 301766561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 80, value 38. -/
theorem cell6_meet : iter 80 33529618 = iter 80 301766561 := by
  decide +kernel
/-- Cell 7 at j = 454: u = 35 + 454*256 = 116259, B = 66965266, arrivals 115/107. -/
theorem cell7_arrivals :
    iter 115 66965266 = 1 ∧ iter 107 602687393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66965266 ↔ P 602687393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 114, value 2. -/
theorem cell7_meet : iter 114 66965266 = iter 114 602687393 := by
  decide +kernel
/-- Cell 8 at j = 454: u = 419 + 454*512 = 232867, B = 134131474, arrivals 154/108. -/
theorem cell8_arrivals :
    iter 154 134131474 = 1 ∧ iter 108 1207183265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134131474 ↔ P 1207183265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 134131474 = iter 153 1207183265 := by
  decide +kernel
/-- Cell 9 at j = 454: u = 675 + 454*1024 = 465571, B = 268168978, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 268168978 = 1 ∧ iter 128 2413520801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268168978 ↔ P 2413520801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 159455. -/
theorem cell9_meet : iter 44 268168978 = iter 44 2413520801 := by
  decide +kernel
/-- Cell 10 at j = 454: u = 163 + 454*2048 = 929955, B = 535654162, arrivals 156/175. -/
theorem cell10_arrivals :
    iter 156 535654162 = 1 ∧ iter 175 4820887457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535654162 ↔ P 4820887457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 535654162 ≠ iter k 4820887457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 454: u = 1187 + 454*4096 = 1860771, B = 1071804178, arrivals 157/176. -/
theorem cell11_arrivals :
    iter 157 1071804178 = 1 ∧ iter 176 9646237601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071804178 ↔ P 9646237601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1071804178 ≠ iter k 9646237601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 454: u = 7331 + 454*8192 = 3726499, B = 2146463506, arrivals 101/101. -/
theorem cell12_arrivals :
    iter 101 2146463506 = 1 ∧ iter 101 19318171553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2146463506 ↔ P 19318171553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 34112. -/
theorem cell12_meet : iter 73 2146463506 = iter 73 19318171553 := by
  decide +kernel
/-- Cell 13 at j = 454: u = 3235 + 454*16384 = 7441571, B = 4286344978, arrivals 167/178. -/
theorem cell13_arrivals :
    iter 167 4286344978 = 1 ∧ iter 178 38577104801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4286344978 ↔ P 38577104801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4286344978 ≠ iter k 38577104801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 454: u = 11427 + 454*32768 = 14888099, B = 8575545106, arrivals 84/187. -/
theorem cell14_arrivals :
    iter 84 8575545106 = 1 ∧ iter 187 77179905953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8575545106 ↔ P 77179905953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8575545106 ≠ iter k 77179905953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 454: u = 27811 + 454*131072 = 59534499, B = 34291871506, arrivals 143/265. -/
theorem cell16_arrivals :
    iter 143 34291871506 = 1 ∧ iter 265 308626843553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34291871506 ↔ P 308626843553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 264, value 2. -/
theorem cell16_meet : iter 264 34291871506 = iter 264 308626843553 := by
  decide +kernel
/-- Cell 17 at j = 454: u = 224419 + 454*262144 = 119237795, B = 68680970002, arrivals 106/209. -/
theorem cell17_arrivals :
    iter 106 68680970002 = 1 ∧ iter 209 618128730017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68680970002 ↔ P 618128730017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 68680970002 ≠ iter k 618128730017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 454: u = 93347 + 454*524288 = 238120099, B = 137157177106, arrivals 145/172. -/
theorem cell18_arrivals :
    iter 145 137157177106 = 1 ∧ iter 172 1234414593953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137157177106 ↔ P 1234414593953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 137157177106 ≠ iter k 1234414593953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 454: u = 409824419 + 454*452984832 = 206064938147, B = 118693404372754, arrivals 196/215. -/
theorem cell28_arrivals :
    iter 196 118693404372754 = 1 ∧ iter 215 1068240639354785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118693404372754 ↔ P 1068240639354785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 118693404372754 ≠ iter k 1068240639354785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 454: [4, 5, 10, 11, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8379154 ≠ iter k 75412385 ∧
    iter k 16738066 ≠ iter k 150642593 ∧
    iter k 535654162 ≠ iter k 4820887457 ∧
    iter k 1071804178 ≠ iter k 9646237601 ∧
    iter k 4286344978 ≠ iter k 38577104801 ∧
    iter k 8575545106 ≠ iter k 77179905953 ∧
    iter k 68680970002 ≠ iter k 618128730017 ∧
    iter k 137157177106 ≠ iter k 1234414593953 ∧
    iter k 118693404372754 ≠ iter k 1068240639354785 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ454
