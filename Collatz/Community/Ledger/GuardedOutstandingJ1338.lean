set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1338.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1338, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1338 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1338.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1338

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










/-- Cell 0 at j = 1338: u = 0 + 1338*2 = 2676, B = 1541458, arrivals 108/138. -/
theorem cell0_arrivals :
    iter 108 1541458 = 1 ∧ iter 138 13873121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1541458 ↔ P 13873121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 1541458 = iter 137 13873121 := by
  decide +kernel
/-- Cell 1 at j = 1338: u = 1 + 1338*4 = 5353, B = 3083410, arrivals 139/101. -/
theorem cell1_arrivals :
    iter 139 3083410 = 1 ∧ iter 101 27750689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3083410 ↔ P 27750689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 3083410 = iter 138 27750689 := by
  decide +kernel
/-- Cell 2 at j = 1338: u = 7 + 1338*8 = 10711, B = 6169618, arrivals 72/94. -/
theorem cell2_arrivals :
    iter 72 6169618 = 1 ∧ iter 94 55526561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6169618 ↔ P 55526561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 6169618 = iter 93 55526561 := by
  decide +kernel
/-- Cell 3 at j = 1338: u = 11 + 1338*16 = 21419, B = 12337426, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 12337426 = 1 ∧ iter 111 111036833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12337426 ↔ P 111036833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 376022. -/
theorem cell3_meet : iter 51 12337426 = iter 51 111036833 := by
  decide +kernel
/-- Cell 4 at j = 1338: u = 19 + 1338*32 = 42835, B = 24673042, arrivals 158/96. -/
theorem cell4_arrivals :
    iter 158 24673042 = 1 ∧ iter 96 222057377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24673042 ↔ P 222057377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 24673042 = iter 157 222057377 := by
  decide +kernel
/-- Cell 5 at j = 1338: u = 3 + 1338*64 = 85635, B = 49325842, arrivals 113/94. -/
theorem cell5_arrivals :
    iter 113 49325842 = 1 ∧ iter 94 443932577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49325842 ↔ P 443932577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49325842 ≠ iter k 443932577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1338: u = 99 + 1338*128 = 171363, B = 98705170, arrivals 144/98. -/
theorem cell6_arrivals :
    iter 144 98705170 = 1 ∧ iter 98 888346529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98705170 ↔ P 888346529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 98705170 = iter 143 888346529 := by
  decide +kernel
/-- Cell 7 at j = 1338: u = 35 + 1338*256 = 342563, B = 197316370, arrivals 126/115. -/
theorem cell7_arrivals :
    iter 126 197316370 = 1 ∧ iter 115 1775847329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197316370 ↔ P 1775847329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 197316370 ≠ iter k 1775847329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1338: u = 419 + 1338*512 = 685475, B = 394833682, arrivals 162/100. -/
theorem cell8_arrivals :
    iter 162 394833682 = 1 ∧ iter 100 3553503137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394833682 ↔ P 3553503137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 394833682 = iter 161 3553503137 := by
  decide +kernel
/-- Cell 9 at j = 1338: u = 675 + 1338*1024 = 1370787, B = 789573394, arrivals 79/174. -/
theorem cell9_arrivals :
    iter 79 789573394 = 1 ∧ iter 174 7106160545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789573394 ↔ P 7106160545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 789573394 ≠ iter k 7106160545 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1338: u = 163 + 1338*2048 = 2740387, B = 1578462994, arrivals 118/164. -/
theorem cell10_arrivals :
    iter 118 1578462994 = 1 ∧ iter 164 14206166945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1578462994 ↔ P 14206166945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1578462994 = iter 163 14206166945 := by
  decide +kernel
/-- Cell 11 at j = 1338: u = 1187 + 1338*4096 = 5481635, B = 3157421842, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 3157421842 = 1 ∧ iter 176 28416796577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3157421842 ↔ P 28416796577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 84388169. -/
theorem cell11_meet : iter 29 3157421842 = iter 29 28416796577 := by
  decide +kernel
/-- Cell 12 at j = 1338: u = 7331 + 1338*8192 = 10968227, B = 6317698834, arrivals 158/166. -/
theorem cell12_arrivals :
    iter 158 6317698834 = 1 ∧ iter 166 56859289505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6317698834 ↔ P 56859289505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6317698834 = iter 165 56859289505 := by
  decide +kernel
/-- Cell 13 at j = 1338: u = 3235 + 1338*16384 = 21925027, B = 12628815634, arrivals 135/151. -/
theorem cell13_arrivals :
    iter 135 12628815634 = 1 ∧ iter 151 113659340705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12628815634 ↔ P 113659340705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 12628815634 = iter 150 113659340705 := by
  decide +kernel
/-- Cell 14 at j = 1338: u = 11427 + 1338*32768 = 43855011, B = 25260486418, arrivals 122/179. -/
theorem cell14_arrivals :
    iter 122 25260486418 = 1 ∧ iter 179 227344377761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25260486418 ↔ P 227344377761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25260486418 ≠ iter k 227344377761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1338: u = 27811 + 1338*131072 = 175402147, B = 101031636754, arrivals 138/135. -/
theorem cell16_arrivals :
    iter 138 101031636754 = 1 ∧ iter 135 909284730785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101031636754 ↔ P 909284730785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 101031636754 ≠ iter k 909284730785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1338: u = 224419 + 1338*262144 = 350973091, B = 202160500498, arrivals 139/209. -/
theorem cell17_arrivals :
    iter 139 202160500498 = 1 ∧ iter 209 1819444504481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202160500498 ↔ P 1819444504481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 202160500498 = iter 208 1819444504481 := by
  decide +kernel
/-- Cell 18 at j = 1338: u = 93347 + 1338*524288 = 701590691, B = 404116238098, arrivals 229/107. -/
theorem cell18_arrivals :
    iter 229 404116238098 = 1 ∧ iter 107 3637046142881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404116238098 ↔ P 3637046142881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 404116238098 = iter 228 3637046142881 := by
  decide +kernel
/-- Cell 28 at j = 1338: u = 409824419 + 1338*452984832 = 606503529635, B = 349346033069842, arrivals 177/234. -/
theorem cell28_arrivals :
    iter 177 349346033069842 = 1 ∧ iter 234 3144114297628577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349346033069842 ↔ P 3144114297628577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 349346033069842 ≠ iter k 3144114297628577 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1338: [5, 7, 9, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 49325842 ≠ iter k 443932577 ∧
    iter k 197316370 ≠ iter k 1775847329 ∧
    iter k 789573394 ≠ iter k 7106160545 ∧
    iter k 25260486418 ≠ iter k 227344377761 ∧
    iter k 101031636754 ≠ iter k 909284730785 ∧
    iter k 349346033069842 ≠ iter k 3144114297628577 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1338
