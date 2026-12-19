set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4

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



/-- Cell 0 at j = 4: u = 0 + 4*2 = 8, B = 4690, arrivals 98/144. -/
theorem cell0_arrivals :
    iter 98 4690 = 1 ∧ iter 144 42209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4690 ↔ P 42209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 4690 = iter 143 42209 := by
  decide +kernel
/-- Cell 1 at j = 4: u = 1 + 4*4 = 17, B = 9874, arrivals 88/42. -/
theorem cell1_arrivals :
    iter 88 9874 = 1 ∧ iter 42 88865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9874 ↔ P 88865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 87, value 2. -/
theorem cell1_meet : iter 87 9874 = iter 87 88865 := by
  decide +kernel
/-- Cell 2 at j = 4: u = 7 + 4*8 = 39, B = 22546, arrivals 132/78. -/
theorem cell2_arrivals :
    iter 132 22546 = 1 ∧ iter 78 202913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22546 ↔ P 202913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 22546 = iter 131 202913 := by
  decide +kernel
/-- Cell 3 at j = 4: u = 11 + 4*16 = 75, B = 43282, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 43282 = 1 ∧ iter 125 389537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43282 ↔ P 389537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 47. -/
theorem cell3_meet : iter 59 43282 = iter 59 389537 := by
  decide +kernel
/-- Cell 4 at j = 4: u = 19 + 4*32 = 147, B = 84754, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 84754 = 1 ∧ iter 88 762785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84754 ↔ P 762785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 2387. -/
theorem cell4_meet : iter 21 84754 = iter 21 762785 := by
  decide +kernel
/-- Cell 5 at j = 4: u = 3 + 4*64 = 259, B = 149266, arrivals 130/92. -/
theorem cell5_arrivals :
    iter 130 149266 = 1 ∧ iter 92 1343393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149266 ↔ P 1343393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 149266 = iter 129 1343393 := by
  decide +kernel
/-- Cell 6 at j = 4: u = 99 + 4*128 = 611, B = 352018, arrivals 82/128. -/
theorem cell6_arrivals :
    iter 82 352018 = 1 ∧ iter 128 3168161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352018 ↔ P 3168161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 352018 = iter 127 3168161 := by
  decide +kernel
/-- Cell 7 at j = 4: u = 35 + 4*256 = 1059, B = 610066, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 610066 = 1 ∧ iter 75 5490593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610066 ↔ P 5490593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61076. -/
theorem cell7_meet : iter 16 610066 = iter 16 5490593 := by
  decide +kernel
/-- Cell 8 at j = 4: u = 419 + 4*512 = 2467, B = 1421074, arrivals 84/130. -/
theorem cell8_arrivals :
    iter 84 1421074 = 1 ∧ iter 130 12789665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1421074 ↔ P 12789665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 1421074 = iter 129 12789665 := by
  decide +kernel
/-- Cell 9 at j = 4: u = 675 + 4*1024 = 4771, B = 2748178, arrivals 142/150. -/
theorem cell9_arrivals :
    iter 142 2748178 = 1 ∧ iter 150 24733601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2748178 ↔ P 24733601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 2748178 = iter 149 24733601 := by
  decide +kernel
/-- Cell 10 at j = 4: u = 163 + 4*2048 = 8355, B = 4812562, arrivals 81/116. -/
theorem cell10_arrivals :
    iter 81 4812562 = 1 ∧ iter 116 43313057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4812562 ↔ P 43313057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4812562 ≠ iter k 43313057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4: u = 1187 + 4*4096 = 17571, B = 10120978, arrivals 106/90. -/
theorem cell11_arrivals :
    iter 106 10120978 = 1 ∧ iter 90 91088801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10120978 ↔ P 91088801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 2. -/
theorem cell11_meet : iter 105 10120978 = iter 105 91088801 := by
  decide +kernel
/-- Cell 12 at j = 4: u = 7331 + 4*8192 = 40099, B = 23097106, arrivals 58/153. -/
theorem cell12_arrivals :
    iter 58 23097106 = 1 ∧ iter 153 207873953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23097106 ↔ P 207873953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 23097106 ≠ iter k 207873953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4: u = 3235 + 4*16384 = 68771, B = 39612178, arrivals 100/100. -/
theorem cell13_arrivals :
    iter 100 39612178 = 1 ∧ iter 100 356509601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39612178 ↔ P 356509601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 4718. -/
theorem cell13_meet : iter 59 39612178 = iter 59 356509601 := by
  decide +kernel
/-- Cell 14 at j = 4: u = 11427 + 4*32768 = 142499, B = 82079506, arrivals 109/109. -/
theorem cell14_arrivals :
    iter 109 82079506 = 1 ∧ iter 109 738715553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82079506 ↔ P 738715553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 390440. -/
theorem cell14_meet : iter 41 82079506 = iter 41 738715553 := by
  decide +kernel
/-- Cell 16 at j = 4: u = 27811 + 4*131072 = 552099, B = 318009106, arrivals 130/187. -/
theorem cell16_arrivals :
    iter 130 318009106 = 1 ∧ iter 187 2862081953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318009106 ↔ P 2862081953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 318009106 ≠ iter k 2862081953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4: u = 224419 + 4*262144 = 1272995, B = 733245202, arrivals 223/147. -/
theorem cell17_arrivals :
    iter 223 733245202 = 1 ∧ iter 147 6599206817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733245202 ↔ P 6599206817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 733245202 = iter 222 6599206817 := by
  decide +kernel
/-- Cell 18 at j = 4: u = 93347 + 4*524288 = 2190499, B = 1261727506, arrivals 135/124. -/
theorem cell18_arrivals :
    iter 135 1261727506 = 1 ∧ iter 124 11355547553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1261727506 ↔ P 11355547553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1261727506 ≠ iter k 11355547553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4: u = 409824419 + 4*452984832 = 2221763747, B = 1279735918354, arrivals 161/218. -/
theorem cell28_arrivals :
    iter 161 1279735918354 = 1 ∧ iter 218 11517623265185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1279735918354 ↔ P 11517623265185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1279735918354 ≠ iter k 11517623265185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The five opposite-parity cells at j = 4: [10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4812562 ≠ iter k 43313057 ∧
    iter k 23097106 ≠ iter k 207873953 ∧
    iter k 318009106 ≠ iter k 2862081953 ∧
    iter k 1261727506 ≠ iter k 11355547553 ∧
    iter k 1279735918354 ≠ iter k 11517623265185 :=
  ⟨cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4
