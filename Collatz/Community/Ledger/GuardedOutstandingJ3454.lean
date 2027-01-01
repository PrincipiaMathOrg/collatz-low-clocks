set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3454.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3454, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3454 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3454.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3454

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










/-- Cell 0 at j = 3454: u = 0 + 3454*2 = 6908, B = 3979090, arrivals 111/84. -/
theorem cell0_arrivals :
    iter 111 3979090 = 1 ∧ iter 84 35811809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3979090 ↔ P 35811809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3979090 ≠ iter k 35811809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3454: u = 1 + 3454*4 = 13817, B = 7958674, arrivals 169/112. -/
theorem cell1_arrivals :
    iter 169 7958674 = 1 ∧ iter 112 71628065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7958674 ↔ P 71628065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7958674 ≠ iter k 71628065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3454: u = 7 + 3454*8 = 27639, B = 15920146, arrivals 113/86. -/
theorem cell2_arrivals :
    iter 113 15920146 = 1 ∧ iter 86 143281313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15920146 ↔ P 143281313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15920146 ≠ iter k 143281313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3454: u = 11 + 3454*16 = 55275, B = 31838482, arrivals 87/293. -/
theorem cell3_arrivals :
    iter 87 31838482 = 1 ∧ iter 293 286546337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31838482 ↔ P 286546337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 292, value 2. -/
theorem cell3_meet : iter 292 31838482 = iter 292 286546337 := by
  decide +kernel
/-- Cell 4 at j = 3454: u = 19 + 3454*32 = 110547, B = 63675154, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 63675154 = 1 ∧ iter 88 573076385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63675154 ↔ P 573076385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 4493. -/
theorem cell4_meet : iter 55 63675154 = iter 55 573076385 := by
  decide +kernel
/-- Cell 5 at j = 3454: u = 3 + 3454*64 = 221059, B = 127330066, arrivals 89/192. -/
theorem cell5_arrivals :
    iter 89 127330066 = 1 ∧ iter 192 1145970593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127330066 ↔ P 1145970593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127330066 ≠ iter k 1145970593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3454: u = 99 + 3454*128 = 442211, B = 254713618, arrivals 117/296. -/
theorem cell6_arrivals :
    iter 117 254713618 = 1 ∧ iter 296 2292422561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254713618 ↔ P 2292422561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 254713618 ≠ iter k 2292422561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3454: u = 35 + 3454*256 = 884259, B = 509333266, arrivals 194/91. -/
theorem cell7_arrivals :
    iter 194 509333266 = 1 ∧ iter 91 4583999393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509333266 ↔ P 4583999393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 509333266 ≠ iter k 4583999393 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3454: u = 419 + 3454*512 = 1768867, B = 1018867474, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1018867474 = 1 ∧ iter 111 9169807265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018867474 ↔ P 9169807265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 114752018. -/
theorem cell8_meet : iter 19 1018867474 = iter 19 9169807265 := by
  decide +kernel
/-- Cell 9 at j = 3454: u = 675 + 3454*1024 = 3537571, B = 2037640978, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2037640978 = 1 ∧ iter 120 18338768801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2037640978 ↔ P 18338768801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 641. -/
theorem cell9_meet : iter 85 2037640978 = iter 85 18338768801 := by
  decide +kernel
/-- Cell 10 at j = 3454: u = 163 + 3454*2048 = 7073955, B = 4074598162, arrivals 197/197. -/
theorem cell10_arrivals :
    iter 197 4074598162 = 1 ∧ iter 197 36671383457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4074598162 ↔ P 36671383457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 10388. -/
theorem cell10_meet : iter 101 4074598162 = iter 101 36671383457 := by
  decide +kernel
/-- Cell 11 at j = 3454: u = 1187 + 3454*4096 = 14148771, B = 8149692178, arrivals 179/244. -/
theorem cell11_arrivals :
    iter 179 8149692178 = 1 ∧ iter 244 73347229601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8149692178 ↔ P 73347229601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8149692178 ≠ iter k 73347229601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3454: u = 7331 + 3454*8192 = 28302499, B = 16302239506, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 16302239506 = 1 ∧ iter 123 146720155553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16302239506 ↔ P 146720155553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 62, value 727823. -/
theorem cell12_meet : iter 62 16302239506 = iter 62 146720155553 := by
  decide +kernel
/-- Cell 13 at j = 3454: u = 3235 + 3454*16384 = 56593571, B = 32597896978, arrivals 246/181. -/
theorem cell13_arrivals :
    iter 246 32597896978 = 1 ∧ iter 181 293381072801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32597896978 ↔ P 293381072801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32597896978 ≠ iter k 293381072801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3454: u = 11427 + 3454*32768 = 113192099, B = 65198649106, arrivals 182/177. -/
theorem cell14_arrivals :
    iter 182 65198649106 = 1 ∧ iter 177 586787841953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65198649106 ↔ P 586787841953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65198649106 ≠ iter k 586787841953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3454: u = 27811 + 3454*131072 = 452750499, B = 260784287506, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 260784287506 = 1 ∧ iter 157 2347058587553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260784287506 ↔ P 2347058587553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 21805724. -/
theorem cell16_meet : iter 50 260784287506 = iter 50 2347058587553 := by
  decide +kernel
/-- Cell 17 at j = 3454: u = 224419 + 3454*262144 = 905669795, B = 521665802002, arrivals 128/158. -/
theorem cell17_arrivals :
    iter 128 521665802002 = 1 ∧ iter 158 4694992218017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521665802002 ↔ P 4694992218017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 521665802002 = iter 157 4694992218017 := by
  decide +kernel
/-- Cell 18 at j = 3454: u = 93347 + 3454*524288 = 1810984099, B = 1043126841106, arrivals 251/159. -/
theorem cell18_arrivals :
    iter 251 1043126841106 = 1 ∧ iter 159 9388141569953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043126841106 ↔ P 9388141569953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1043126841106 = iter 250 9388141569953 := by
  decide +kernel
/-- Cell 28 at j = 3454: u = 409824419 + 3454*452984832 = 1565019434147, B = 901451194068754, arrivals 275/275. -/
theorem cell28_arrivals :
    iter 275 901451194068754 = 1 ∧ iter 275 8113060746618785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901451194068754 ↔ P 8113060746618785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 28847. -/
theorem cell28_meet : iter 168 901451194068754 = iter 168 8113060746618785 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3454: [0, 1, 2, 5, 6, 7, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3979090 ≠ iter k 35811809 ∧
    iter k 7958674 ≠ iter k 71628065 ∧
    iter k 15920146 ≠ iter k 143281313 ∧
    iter k 127330066 ≠ iter k 1145970593 ∧
    iter k 254713618 ≠ iter k 2292422561 ∧
    iter k 509333266 ≠ iter k 4583999393 ∧
    iter k 8149692178 ≠ iter k 73347229601 ∧
    iter k 32597896978 ≠ iter k 293381072801 ∧
    iter k 65198649106 ≠ iter k 586787841953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3454
