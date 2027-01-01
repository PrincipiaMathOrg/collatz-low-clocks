set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 316.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 316, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 316 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 316.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ316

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










/-- Cell 0 at j = 316: u = 0 + 316*2 = 632, B = 364114, arrivals 60/112. -/
theorem cell0_arrivals :
    iter 60 364114 = 1 ∧ iter 112 3277025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364114 ↔ P 3277025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 364114 = iter 111 3277025 := by
  decide +kernel
/-- Cell 1 at j = 316: u = 1 + 316*4 = 1265, B = 728722, arrivals 64/118. -/
theorem cell1_arrivals :
    iter 64 728722 = 1 ∧ iter 118 6558497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728722 ↔ P 6558497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 728722 = iter 117 6558497 := by
  decide +kernel
/-- Cell 2 at j = 316: u = 7 + 316*8 = 2535, B = 1460242, arrivals 111/176. -/
theorem cell2_arrivals :
    iter 111 1460242 = 1 ∧ iter 176 13142177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1460242 ↔ P 13142177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1460242 ≠ iter k 13142177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 316: u = 11 + 316*16 = 5067, B = 2918674, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 2918674 = 1 ∧ iter 131 26268065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2918674 ↔ P 26268065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 15029. -/
theorem cell3_meet : iter 71 2918674 = iter 71 26268065 := by
  decide +kernel
/-- Cell 4 at j = 316: u = 19 + 316*32 = 10131, B = 5835538, arrivals 121/113. -/
theorem cell4_arrivals :
    iter 121 5835538 = 1 ∧ iter 113 52519841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5835538 ↔ P 52519841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 5835538 = iter 120 52519841 := by
  decide +kernel
/-- Cell 5 at j = 316: u = 3 + 316*64 = 20227, B = 11650834, arrivals 103/95. -/
theorem cell5_arrivals :
    iter 103 11650834 = 1 ∧ iter 95 104857505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11650834 ↔ P 104857505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 2. -/
theorem cell5_meet : iter 102 11650834 = iter 102 104857505 := by
  decide +kernel
/-- Cell 6 at j = 316: u = 99 + 316*128 = 40547, B = 23355154, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 23355154 = 1 ∧ iter 207 210196385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23355154 ↔ P 210196385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 2219420. -/
theorem cell6_meet : iter 24 23355154 = iter 24 210196385 := by
  decide +kernel
/-- Cell 7 at j = 316: u = 35 + 316*256 = 80931, B = 46616338, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 46616338 = 1 ∧ iter 105 419547041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46616338 ↔ P 419547041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4666898. -/
theorem cell7_meet : iter 16 46616338 = iter 16 419547041 := by
  decide +kernel
/-- Cell 8 at j = 316: u = 419 + 316*512 = 162211, B = 93433618, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 93433618 = 1 ∧ iter 144 840902561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93433618 ↔ P 840902561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 986546. -/
theorem cell8_meet : iter 24 93433618 = iter 24 840902561 := by
  decide +kernel
/-- Cell 9 at j = 316: u = 675 + 316*1024 = 324259, B = 186773266, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 186773266 = 1 ∧ iter 164 1680959393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186773266 ↔ P 1680959393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 1109306. -/
theorem cell9_meet : iter 28 186773266 = iter 28 1680959393 := by
  decide +kernel
/-- Cell 10 at j = 316: u = 163 + 316*2048 = 647331, B = 372862738, arrivals 73/122. -/
theorem cell10_arrivals :
    iter 73 372862738 = 1 ∧ iter 122 3355764641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372862738 ↔ P 3355764641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 372862738 ≠ iter k 3355764641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 316: u = 1187 + 316*4096 = 1295523, B = 746221330, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 746221330 = 1 ∧ iter 128 6715991969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746221330 ↔ P 6715991969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 5909393. -/
theorem cell11_meet : iter 26 746221330 = iter 26 6715991969 := by
  decide +kernel
/-- Cell 12 at j = 316: u = 7331 + 316*8192 = 2596003, B = 1495297810, arrivals 83/124. -/
theorem cell12_arrivals :
    iter 83 1495297810 = 1 ∧ iter 124 13457680289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1495297810 ↔ P 13457680289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1495297810 ≠ iter k 13457680289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 316: u = 3235 + 316*16384 = 5180579, B = 2984013586, arrivals 195/149. -/
theorem cell13_arrivals :
    iter 195 2984013586 = 1 ∧ iter 149 26856122273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2984013586 ↔ P 26856122273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 2984013586 = iter 194 26856122273 := by
  decide +kernel
/-- Cell 14 at j = 316: u = 11427 + 316*32768 = 10366115, B = 5970882322, arrivals 196/150. -/
theorem cell14_arrivals :
    iter 196 5970882322 = 1 ∧ iter 150 53737940897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5970882322 ↔ P 53737940897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 5970882322 = iter 195 53737940897 := by
  decide +kernel
/-- Cell 16 at j = 316: u = 27811 + 316*131072 = 41446563, B = 23873220370, arrivals 209/114. -/
theorem cell16_arrivals :
    iter 209 23873220370 = 1 ∧ iter 114 214858983329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23873220370 ↔ P 214858983329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 23873220370 ≠ iter k 214858983329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 316: u = 224419 + 316*262144 = 83061923, B = 47843667730, arrivals 88/218. -/
theorem cell17_arrivals :
    iter 88 47843667730 = 1 ∧ iter 218 430593009569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47843667730 ↔ P 430593009569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 47843667730 = iter 217 430593009569 := by
  decide +kernel
/-- Cell 18 at j = 316: u = 93347 + 316*524288 = 165768355, B = 95482572562, arrivals 146/162. -/
theorem cell18_arrivals :
    iter 146 95482572562 = 1 ∧ iter 162 859343153057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95482572562 ↔ P 859343153057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 95482572562 = iter 161 859343153057 := by
  decide +kernel
/-- Cell 28 at j = 316: u = 409824419 + 316*452984832 = 143553031331, B = 82686546046738, arrivals 197/224. -/
theorem cell28_arrivals :
    iter 197 82686546046738 = 1 ∧ iter 224 744178914420641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82686546046738 ↔ P 744178914420641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 82686546046738 ≠ iter k 744178914420641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 316: [2, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1460242 ≠ iter k 13142177 ∧
    iter k 372862738 ≠ iter k 3355764641 ∧
    iter k 1495297810 ≠ iter k 13457680289 ∧
    iter k 23873220370 ≠ iter k 214858983329 ∧
    iter k 82686546046738 ≠ iter k 744178914420641 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ316
