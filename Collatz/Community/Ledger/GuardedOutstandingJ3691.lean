set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3691.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3691, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3691 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3691.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3691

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










/-- Cell 0 at j = 3691: u = 0 + 3691*2 = 7382, B = 4252114, arrivals 92/130. -/
theorem cell0_arrivals :
    iter 92 4252114 = 1 ∧ iter 130 38269025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4252114 ↔ P 38269025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4252114 = iter 129 38269025 := by
  decide +kernel
/-- Cell 1 at j = 3691: u = 1 + 3691*4 = 14765, B = 8504722, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8504722 = 1 ∧ iter 101 76542497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8504722 ↔ P 76542497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 48602. -/
theorem cell1_meet : iter 55 8504722 = iter 55 76542497 := by
  decide +kernel
/-- Cell 2 at j = 3691: u = 7 + 3691*8 = 29535, B = 17012242, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 17012242 = 1 ∧ iter 132 153110177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17012242 ↔ P 153110177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 7202. -/
theorem cell2_meet : iter 54 17012242 = iter 54 153110177 := by
  decide +kernel
/-- Cell 3 at j = 3691: u = 11 + 3691*16 = 59067, B = 34022674, arrivals 103/95. -/
theorem cell3_arrivals :
    iter 103 34022674 = 1 ∧ iter 95 306204065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34022674 ↔ P 306204065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 34022674 = iter 102 306204065 := by
  decide +kernel
/-- Cell 4 at j = 3691: u = 19 + 3691*32 = 118131, B = 68043538, arrivals 180/107. -/
theorem cell4_arrivals :
    iter 180 68043538 = 1 ∧ iter 107 612391841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68043538 ↔ P 612391841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68043538 ≠ iter k 612391841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3691: u = 3 + 3691*64 = 236227, B = 136066834, arrivals 157/162. -/
theorem cell5_arrivals :
    iter 157 136066834 = 1 ∧ iter 162 1224601505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136066834 ↔ P 1224601505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136066834 ≠ iter k 1224601505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3691: u = 99 + 3691*128 = 472547, B = 272187154, arrivals 144/106. -/
theorem cell6_arrivals :
    iter 144 272187154 = 1 ∧ iter 106 2449684385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272187154 ↔ P 2449684385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 272187154 = iter 143 2449684385 := by
  decide +kernel
/-- Cell 7 at j = 3691: u = 35 + 3691*256 = 944931, B = 544280338, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 544280338 = 1 ∧ iter 145 4898523041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544280338 ↔ P 4898523041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 275853053. -/
theorem cell7_meet : iter 20 544280338 = iter 20 4898523041 := by
  decide +kernel
/-- Cell 8 at j = 3691: u = 419 + 3691*512 = 1890211, B = 1088761618, arrivals 160/138. -/
theorem cell8_arrivals :
    iter 160 1088761618 = 1 ∧ iter 138 9798854561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088761618 ↔ P 9798854561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 1088761618 = iter 159 9798854561 := by
  decide +kernel
/-- Cell 9 at j = 3691: u = 675 + 3691*1024 = 3780259, B = 2177429266, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2177429266 = 1 ∧ iter 185 19596863393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2177429266 ↔ P 19596863393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 90, value 15590. -/
theorem cell9_meet : iter 90 2177429266 = iter 90 19596863393 := by
  decide +kernel
/-- Cell 10 at j = 3691: u = 163 + 3691*2048 = 7559331, B = 4354174738, arrivals 148/140. -/
theorem cell10_arrivals :
    iter 148 4354174738 = 1 ∧ iter 140 39187572641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4354174738 ↔ P 39187572641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4354174738 = iter 147 39187572641 := by
  decide +kernel
/-- Cell 11 at j = 3691: u = 1187 + 3691*4096 = 15119523, B = 8708845330, arrivals 336/111. -/
theorem cell11_arrivals :
    iter 336 8708845330 = 1 ∧ iter 111 78379607969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8708845330 ↔ P 78379607969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8708845330 ≠ iter k 78379607969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3691: u = 7331 + 3691*8192 = 30244003, B = 17420545810, arrivals 150/226. -/
theorem cell12_arrivals :
    iter 150 17420545810 = 1 ∧ iter 226 156784912289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17420545810 ↔ P 156784912289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 17420545810 = iter 225 156784912289 := by
  decide +kernel
/-- Cell 13 at j = 3691: u = 3235 + 3691*16384 = 60476579, B = 34834509586, arrivals 116/143. -/
theorem cell13_arrivals :
    iter 116 34834509586 = 1 ∧ iter 143 313510586273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34834509586 ↔ P 313510586273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34834509586 ≠ iter k 313510586273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3691: u = 11427 + 3691*32768 = 120958115, B = 69671874322, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 69671874322 = 1 ∧ iter 152 627046868897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69671874322 ↔ P 627046868897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 1050995. -/
theorem cell14_meet : iter 81 69671874322 = iter 81 627046868897 := by
  decide +kernel
/-- Cell 16 at j = 3691: u = 27811 + 3691*131072 = 483814563, B = 278677188370, arrivals 146/168. -/
theorem cell16_arrivals :
    iter 146 278677188370 = 1 ∧ iter 168 2508094695329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278677188370 ↔ P 2508094695329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 278677188370 = iter 167 2508094695329 := by
  decide +kernel
/-- Cell 17 at j = 3691: u = 224419 + 3691*262144 = 967797923, B = 557451603730, arrivals 117/239. -/
theorem cell17_arrivals :
    iter 117 557451603730 = 1 ∧ iter 239 5017064433569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557451603730 ↔ P 5017064433569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 557451603730 = iter 238 5017064433569 := by
  decide +kernel
/-- Cell 18 at j = 3691: u = 93347 + 3691*524288 = 1935240355, B = 1114698444562, arrivals 156/148. -/
theorem cell18_arrivals :
    iter 156 1114698444562 = 1 ∧ iter 148 10032286001057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114698444562 ↔ P 10032286001057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1114698444562 = iter 155 10032286001057 := by
  decide +kernel
/-- Cell 28 at j = 3691: u = 409824419 + 3691*452984832 = 1672376839331, B = 963289059454738, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 963289059454738 = 1 ∧ iter 175 8669601535092641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963289059454738 ↔ P 8669601535092641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 2724580820. -/
theorem cell28_meet : iter 85 963289059454738 = iter 85 8669601535092641 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3691: [4, 5, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 68043538 ≠ iter k 612391841 ∧
    iter k 136066834 ≠ iter k 1224601505 ∧
    iter k 8708845330 ≠ iter k 78379607969 ∧
    iter k 34834509586 ≠ iter k 313510586273 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3691
