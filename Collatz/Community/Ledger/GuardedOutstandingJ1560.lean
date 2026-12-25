set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1560.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1560, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1560 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1560.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1560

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










/-- Cell 0 at j = 1560: u = 0 + 1560*2 = 3120, B = 1797202, arrivals 170/62. -/
theorem cell0_arrivals :
    iter 170 1797202 = 1 ∧ iter 62 16174817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1797202 ↔ P 16174817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 169, value 2. -/
theorem cell0_meet : iter 169 1797202 = iter 169 16174817 := by
  decide +kernel
/-- Cell 1 at j = 1560: u = 1 + 1560*4 = 6241, B = 3594898, arrivals 79/125. -/
theorem cell1_arrivals :
    iter 79 3594898 = 1 ∧ iter 125 32354081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3594898 ↔ P 32354081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 3594898 = iter 124 32354081 := by
  decide +kernel
/-- Cell 2 at j = 1560: u = 7 + 1560*8 = 12487, B = 7192594, arrivals 134/80. -/
theorem cell2_arrivals :
    iter 134 7192594 = 1 ∧ iter 80 64733345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7192594 ↔ P 64733345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7192594 = iter 133 64733345 := by
  decide +kernel
/-- Cell 3 at j = 1560: u = 11 + 1560*16 = 24971, B = 14383378, arrivals 97/81. -/
theorem cell3_arrivals :
    iter 97 14383378 = 1 ∧ iter 81 129450401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14383378 ↔ P 129450401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 14383378 = iter 96 129450401 := by
  decide +kernel
/-- Cell 4 at j = 1560: u = 19 + 1560*32 = 49939, B = 28764946, arrivals 174/174. -/
theorem cell4_arrivals :
    iter 174 28764946 = 1 ∧ iter 174 258884513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28764946 ↔ P 258884513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 18451172. -/
theorem cell4_meet : iter 26 28764946 = iter 26 258884513 := by
  decide +kernel
/-- Cell 5 at j = 1560: u = 3 + 1560*64 = 99843, B = 57509650, arrivals 102/83. -/
theorem cell5_arrivals :
    iter 102 57509650 = 1 ∧ iter 83 517586849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57509650 ↔ P 517586849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57509650 ≠ iter k 517586849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1560: u = 99 + 1560*128 = 199779, B = 115072786, arrivals 84/84. -/
theorem cell6_arrivals :
    iter 84 115072786 = 1 ∧ iter 84 1035655073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115072786 ↔ P 1035655073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 2306657. -/
theorem cell6_meet : iter 31 115072786 = iter 31 1035655073 := by
  decide +kernel
/-- Cell 7 at j = 1560: u = 35 + 1560*256 = 399395, B = 230051602, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 230051602 = 1 ∧ iter 177 2070464417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230051602 ↔ P 2070464417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23031137. -/
theorem cell7_meet : iter 16 230051602 = iter 16 2070464417 := by
  decide +kernel
/-- Cell 8 at j = 1560: u = 419 + 1560*512 = 799139, B = 460304146, arrivals 70/70. -/
theorem cell8_arrivals :
    iter 70 460304146 = 1 ∧ iter 70 4142737313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460304146 ↔ P 4142737313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 34561793. -/
theorem cell8_meet : iter 18 460304146 = iter 18 4142737313 := by
  decide +kernel
/-- Cell 9 at j = 1560: u = 675 + 1560*1024 = 1598115, B = 920514322, arrivals 179/152. -/
theorem cell9_arrivals :
    iter 179 920514322 = 1 ∧ iter 152 8284628897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920514322 ↔ P 8284628897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 920514322 ≠ iter k 8284628897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1560: u = 163 + 1560*2048 = 3195043, B = 1840344850, arrivals 107/172. -/
theorem cell10_arrivals :
    iter 107 1840344850 = 1 ∧ iter 172 16563103649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1840344850 ↔ P 16563103649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1840344850 ≠ iter k 16563103649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1560: u = 1187 + 1560*4096 = 6390947, B = 3681185554, arrivals 89/173. -/
theorem cell11_arrivals :
    iter 89 3681185554 = 1 ∧ iter 173 33130669985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3681185554 ↔ P 33130669985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 3681185554 = iter 172 33130669985 := by
  decide +kernel
/-- Cell 12 at j = 1560: u = 7331 + 1560*8192 = 12786851, B = 7365226258, arrivals 74/158. -/
theorem cell12_arrivals :
    iter 74 7365226258 = 1 ∧ iter 158 66287036321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7365226258 ↔ P 66287036321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 7365226258 = iter 157 66287036321 := by
  decide +kernel
/-- Cell 13 at j = 1560: u = 3235 + 1560*16384 = 25562275, B = 14723870482, arrivals 91/110. -/
theorem cell13_arrivals :
    iter 91 14723870482 = 1 ∧ iter 110 132514834337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14723870482 ↔ P 132514834337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14723870482 ≠ iter k 132514834337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1560: u = 11427 + 1560*32768 = 51129507, B = 29450596114, arrivals 192/157. -/
theorem cell14_arrivals :
    iter 192 29450596114 = 1 ∧ iter 157 265055365025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29450596114 ↔ P 265055365025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29450596114 ≠ iter k 265055365025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1560: u = 27811 + 1560*131072 = 204500131, B = 117792075538, arrivals 205/205. -/
theorem cell16_arrivals :
    iter 205 117792075538 = 1 ∧ iter 205 1060128679841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117792075538 ↔ P 1060128679841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 1253. -/
theorem cell16_meet : iter 120 117792075538 = iter 120 1060128679841 := by
  decide +kernel
/-- Cell 17 at j = 1560: u = 224419 + 1560*262144 = 409169059, B = 235681378066, arrivals 95/233. -/
theorem cell17_arrivals :
    iter 95 235681378066 = 1 ∧ iter 233 2121132402593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235681378066 ↔ P 2121132402593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 232, value 2. -/
theorem cell17_meet : iter 232 235681378066 = iter 232 2121132402593 := by
  decide +kernel
/-- Cell 18 at j = 1560: u = 93347 + 1560*524288 = 817982627, B = 471157993234, arrivals 104/207. -/
theorem cell18_arrivals :
    iter 104 471157993234 = 1 ∧ iter 207 4240421939105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471157993234 ↔ P 4240421939105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 471157993234 ≠ iter k 4240421939105 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1560: u = 409824419 + 1560*452984832 = 707066162339, B = 407270109507346, arrivals 407/407. -/
theorem cell28_arrivals :
    iter 407 407270109507346 = 1 ∧ iter 407 3665430985566113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407270109507346 ↔ P 3665430985566113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 161442479207. -/
theorem cell28_meet : iter 43 407270109507346 = iter 43 3665430985566113 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1560: [5, 9, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 57509650 ≠ iter k 517586849 ∧
    iter k 920514322 ≠ iter k 8284628897 ∧
    iter k 1840344850 ≠ iter k 16563103649 ∧
    iter k 14723870482 ≠ iter k 132514834337 ∧
    iter k 29450596114 ≠ iter k 265055365025 ∧
    iter k 471157993234 ≠ iter k 4240421939105 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1560
