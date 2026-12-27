set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3156.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3156, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3156 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3156.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3156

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










/-- Cell 0 at j = 3156: u = 0 + 3156*2 = 6312, B = 3635794, arrivals 79/125. -/
theorem cell0_arrivals :
    iter 79 3635794 = 1 ∧ iter 125 32722145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3635794 ↔ P 32722145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3635794 = iter 124 32722145 := by
  decide +kernel
/-- Cell 1 at j = 3156: u = 1 + 3156*4 = 12625, B = 7272082, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7272082 = 1 ∧ iter 77 65448737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7272082 ↔ P 65448737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 7688. -/
theorem cell1_meet : iter 40 7272082 = iter 40 65448737 := by
  decide +kernel
/-- Cell 2 at j = 3156: u = 7 + 3156*8 = 25255, B = 14546962, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 14546962 = 1 ∧ iter 81 130922657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14546962 ↔ P 130922657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 1476209. -/
theorem cell2_meet : iter 35 14546962 = iter 35 130922657 := by
  decide +kernel
/-- Cell 3 at j = 3156: u = 11 + 3156*16 = 50507, B = 29092114, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 29092114 = 1 ∧ iter 147 261829025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29092114 ↔ P 261829025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 5248415. -/
theorem cell3_meet : iter 31 29092114 = iter 31 261829025 := by
  decide +kernel
/-- Cell 4 at j = 3156: u = 19 + 3156*32 = 101011, B = 58182418, arrivals 83/202. -/
theorem cell4_arrivals :
    iter 83 58182418 = 1 ∧ iter 202 523641761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58182418 ↔ P 523641761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58182418 ≠ iter k 523641761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3156: u = 3 + 3156*64 = 201987, B = 116344594, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 116344594 = 1 ∧ iter 111 1047101345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116344594 ↔ P 1047101345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 373988. -/
theorem cell5_meet : iter 59 116344594 = iter 59 1047101345 := by
  decide +kernel
/-- Cell 6 at j = 3156: u = 99 + 3156*128 = 404067, B = 232742674, arrivals 139/85. -/
theorem cell6_arrivals :
    iter 139 232742674 = 1 ∧ iter 85 2094684065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232742674 ↔ P 2094684065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 232742674 = iter 138 2094684065 := by
  decide +kernel
/-- Cell 7 at j = 3156: u = 35 + 3156*256 = 807971, B = 465391378, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 465391378 = 1 ∧ iter 83 4188522401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465391378 ↔ P 4188522401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46591688. -/
theorem cell7_meet : iter 16 465391378 = iter 16 4188522401 := by
  decide +kernel
/-- Cell 8 at j = 3156: u = 419 + 3156*512 = 1616291, B = 930983698, arrivals 206/136. -/
theorem cell8_arrivals :
    iter 206 930983698 = 1 ∧ iter 136 8378853281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930983698 ↔ P 8378853281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 930983698 = iter 205 8378853281 := by
  decide +kernel
/-- Cell 9 at j = 3156: u = 675 + 3156*1024 = 3232419, B = 1861873426, arrivals 123/226. -/
theorem cell9_arrivals :
    iter 123 1861873426 = 1 ∧ iter 226 16756860833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1861873426 ↔ P 16756860833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1861873426 ≠ iter k 16756860833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3156: u = 163 + 3156*2048 = 6463651, B = 3723063058, arrivals 138/143. -/
theorem cell10_arrivals :
    iter 138 3723063058 = 1 ∧ iter 143 33507567521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3723063058 ↔ P 33507567521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3723063058 ≠ iter k 33507567521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3156: u = 1187 + 3156*4096 = 12928163, B = 7446621970, arrivals 117/87. -/
theorem cell11_arrivals :
    iter 117 7446621970 = 1 ∧ iter 87 67019597729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7446621970 ↔ P 67019597729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 116, value 2. -/
theorem cell11_meet : iter 116 7446621970 = iter 116 67019597729 := by
  decide +kernel
/-- Cell 12 at j = 3156: u = 7331 + 3156*8192 = 25861283, B = 14896099090, arrivals 145/267. -/
theorem cell12_arrivals :
    iter 145 14896099090 = 1 ∧ iter 267 134064891809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14896099090 ↔ P 134064891809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 14896099090 = iter 266 134064891809 := by
  decide +kernel
/-- Cell 13 at j = 3156: u = 3235 + 3156*16384 = 51711139, B = 29785616146, arrivals 241/176. -/
theorem cell13_arrivals :
    iter 241 29785616146 = 1 ∧ iter 176 268070545313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29785616146 ↔ P 268070545313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29785616146 ≠ iter k 268070545313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3156: u = 11427 + 3156*32768 = 103427235, B = 59574087442, arrivals 139/242. -/
theorem cell14_arrivals :
    iter 139 59574087442 = 1 ∧ iter 242 536166786977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59574087442 ↔ P 536166786977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59574087442 ≠ iter k 536166786977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3156: u = 27811 + 3156*131072 = 413691043, B = 238286040850, arrivals 252/252. -/
theorem cell16_arrivals :
    iter 252 238286040850 = 1 ∧ iter 252 2144574367649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238286040850 ↔ P 2144574367649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 34081337. -/
theorem cell16_meet : iter 73 238286040850 = iter 73 2144574367649 := by
  decide +kernel
/-- Cell 17 at j = 3156: u = 224419 + 3156*262144 = 827550883, B = 476669308690, arrivals 123/123. -/
theorem cell17_arrivals :
    iter 123 476669308690 = 1 ∧ iter 123 4290023778209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476669308690 ↔ P 4290023778209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 85, value 449408. -/
theorem cell17_meet : iter 85 476669308690 = iter 85 4290023778209 := by
  decide +kernel
/-- Cell 18 at j = 3156: u = 93347 + 3156*524288 = 1654746275, B = 953133854482, arrivals 124/319. -/
theorem cell18_arrivals :
    iter 124 953133854482 = 1 ∧ iter 319 8578204690337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953133854482 ↔ P 8578204690337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 953133854482 ≠ iter k 8578204690337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3156: u = 409824419 + 3156*452984832 = 1430029954211, B = 823697253625618, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 823697253625618 = 1 ∧ iter 235 7413275282630561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823697253625618 ↔ P 7413275282630561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 21792233663. -/
theorem cell28_meet : iter 58 823697253625618 = iter 58 7413275282630561 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3156: [4, 9, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 58182418 ≠ iter k 523641761 ∧
    iter k 1861873426 ≠ iter k 16756860833 ∧
    iter k 3723063058 ≠ iter k 33507567521 ∧
    iter k 29785616146 ≠ iter k 268070545313 ∧
    iter k 59574087442 ≠ iter k 536166786977 ∧
    iter k 953133854482 ≠ iter k 8578204690337 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3156
