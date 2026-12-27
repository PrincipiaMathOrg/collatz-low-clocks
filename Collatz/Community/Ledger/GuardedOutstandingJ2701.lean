set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2701.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2701, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2701 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2701.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2701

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










/-- Cell 0 at j = 2701: u = 0 + 2701*2 = 5402, B = 3111634, arrivals 90/128. -/
theorem cell0_arrivals :
    iter 90 3111634 = 1 ∧ iter 128 28004705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3111634 ↔ P 28004705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3111634 = iter 127 28004705 := by
  decide +kernel
/-- Cell 1 at j = 2701: u = 1 + 2701*4 = 10805, B = 6223762, arrivals 56/194. -/
theorem cell1_arrivals :
    iter 56 6223762 = 1 ∧ iter 194 56013857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6223762 ↔ P 56013857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 6223762 = iter 193 56013857 := by
  decide +kernel
/-- Cell 2 at j = 2701: u = 7 + 2701*8 = 21615, B = 12450322, arrivals 176/176. -/
theorem cell2_arrivals :
    iter 176 12450322 = 1 ∧ iter 176 112052897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12450322 ↔ P 112052897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 23717. -/
theorem cell2_meet : iter 55 12450322 = iter 55 112052897 := by
  decide +kernel
/-- Cell 3 at j = 2701: u = 11 + 2701*16 = 43227, B = 24898834, arrivals 169/139. -/
theorem cell3_arrivals :
    iter 169 24898834 = 1 ∧ iter 139 224089505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24898834 ↔ P 224089505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24898834 = iter 168 224089505 := by
  decide +kernel
/-- Cell 4 at j = 2701: u = 19 + 2701*32 = 86451, B = 49795858, arrivals 94/108. -/
theorem cell4_arrivals :
    iter 94 49795858 = 1 ∧ iter 108 448162721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49795858 ↔ P 448162721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 49795858 = iter 107 448162721 := by
  decide +kernel
/-- Cell 5 at j = 2701: u = 3 + 2701*64 = 172867, B = 99571474, arrivals 217/95. -/
theorem cell5_arrivals :
    iter 217 99571474 = 1 ∧ iter 95 896143265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99571474 ↔ P 896143265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 216, value 2. -/
theorem cell5_meet : iter 216 99571474 = iter 216 896143265 := by
  decide +kernel
/-- Cell 6 at j = 2701: u = 99 + 2701*128 = 345827, B = 199196434, arrivals 96/134. -/
theorem cell6_arrivals :
    iter 96 199196434 = 1 ∧ iter 134 1792767905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199196434 ↔ P 1792767905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 199196434 = iter 133 1792767905 := by
  decide +kernel
/-- Cell 7 at j = 2701: u = 35 + 2701*256 = 691491, B = 398298898, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 398298898 = 1 ∧ iter 111 3584690081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398298898 ↔ P 3584690081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 421031. -/
theorem cell7_meet : iter 40 398298898 = iter 40 3584690081 := by
  decide +kernel
/-- Cell 8 at j = 2701: u = 419 + 2701*512 = 1383331, B = 796798738, arrivals 136/98. -/
theorem cell8_arrivals :
    iter 136 796798738 = 1 ∧ iter 98 7171188641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796798738 ↔ P 7171188641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 796798738 = iter 135 7171188641 := by
  decide +kernel
/-- Cell 9 at j = 2701: u = 675 + 2701*1024 = 2766499, B = 1593503506, arrivals 175/145. -/
theorem cell9_arrivals :
    iter 175 1593503506 = 1 ∧ iter 145 14341531553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1593503506 ↔ P 14341531553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1593503506 = iter 174 14341531553 := by
  decide +kernel
/-- Cell 10 at j = 2701: u = 163 + 2701*2048 = 5531811, B = 3186323218, arrivals 114/130. -/
theorem cell10_arrivals :
    iter 114 3186323218 = 1 ∧ iter 130 28676908961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3186323218 ↔ P 28676908961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 3186323218 = iter 129 28676908961 := by
  decide +kernel
/-- Cell 11 at j = 2701: u = 1187 + 2701*4096 = 11064483, B = 6373142290, arrivals 139/215. -/
theorem cell11_arrivals :
    iter 139 6373142290 = 1 ∧ iter 215 57358280609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6373142290 ↔ P 57358280609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 6373142290 = iter 214 57358280609 := by
  decide +kernel
/-- Cell 12 at j = 2701: u = 7331 + 2701*8192 = 22133923, B = 12749139730, arrivals 148/216. -/
theorem cell12_arrivals :
    iter 148 12749139730 = 1 ∧ iter 216 114742257569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12749139730 ↔ P 114742257569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12749139730 = iter 215 114742257569 := by
  decide +kernel
/-- Cell 13 at j = 2701: u = 3235 + 2701*16384 = 44256419, B = 25491697426, arrivals 103/160. -/
theorem cell13_arrivals :
    iter 103 25491697426 = 1 ∧ iter 160 229425276833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25491697426 ↔ P 229425276833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25491697426 ≠ iter k 229425276833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2701: u = 11427 + 2701*32768 = 88517795, B = 50986250002, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 50986250002 = 1 ∧ iter 134 458876250017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50986250002 ↔ P 458876250017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 1642646. -/
theorem cell14_meet : iter 91 50986250002 = iter 91 458876250017 := by
  decide +kernel
/-- Cell 16 at j = 2701: u = 27811 + 2701*131072 = 354053283, B = 203934691090, arrivals 293/220. -/
theorem cell16_arrivals :
    iter 293 203934691090 = 1 ∧ iter 220 1835412219809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203934691090 ↔ P 1835412219809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 203934691090 ≠ iter k 1835412219809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2701: u = 224419 + 2701*262144 = 708275363, B = 407966609170, arrivals 202/107. -/
theorem cell17_arrivals :
    iter 202 407966609170 = 1 ∧ iter 107 3671699482529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407966609170 ↔ P 3671699482529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 407966609170 ≠ iter k 3671699482529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2701: u = 93347 + 2701*524288 = 1416195235, B = 815728455442, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 815728455442 = 1 ∧ iter 138 7341556098977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815728455442 ↔ P 7341556098977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 14438. -/
theorem cell18_meet : iter 105 815728455442 = iter 105 7341556098977 := by
  decide +kernel
/-- Cell 28 at j = 2701: u = 409824419 + 2701*452984832 = 1223921855651, B = 704978988855058, arrivals 159/338. -/
theorem cell28_arrivals :
    iter 159 704978988855058 = 1 ∧ iter 338 6344810899695521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704978988855058 ↔ P 6344810899695521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 704978988855058 ≠ iter k 6344810899695521 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2701: [13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25491697426 ≠ iter k 229425276833 ∧
    iter k 203934691090 ≠ iter k 1835412219809 ∧
    iter k 407966609170 ≠ iter k 3671699482529 ∧
    iter k 704978988855058 ≠ iter k 6344810899695521 :=
  ⟨cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2701
