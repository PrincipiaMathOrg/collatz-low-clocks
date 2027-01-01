set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3418.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3418, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3418 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3418.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3418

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










/-- Cell 0 at j = 3418: u = 0 + 3418*2 = 6836, B = 3937618, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 3937618 = 1 ∧ iter 114 35438561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3937618 ↔ P 35438561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 136856. -/
theorem cell0_meet : iter 73 3937618 = iter 73 35438561 := by
  decide +kernel
/-- Cell 1 at j = 3418: u = 1 + 3418*4 = 13673, B = 7875730, arrivals 123/123. -/
theorem cell1_arrivals :
    iter 123 7875730 = 1 ∧ iter 123 70881569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7875730 ↔ P 70881569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 748424. -/
theorem cell1_meet : iter 24 7875730 = iter 24 70881569 := by
  decide +kernel
/-- Cell 2 at j = 3418: u = 7 + 3418*8 = 27351, B = 15754258, arrivals 170/162. -/
theorem cell2_arrivals :
    iter 170 15754258 = 1 ∧ iter 162 141788321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15754258 ↔ P 141788321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15754258 = iter 169 141788321 := by
  decide +kernel
/-- Cell 3 at j = 3418: u = 11 + 3418*16 = 54699, B = 31506706, arrivals 171/106. -/
theorem cell3_arrivals :
    iter 171 31506706 = 1 ∧ iter 106 283560353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31506706 ↔ P 283560353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31506706 ≠ iter k 283560353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3418: u = 19 + 3418*32 = 109395, B = 63011602, arrivals 172/102. -/
theorem cell4_arrivals :
    iter 172 63011602 = 1 ∧ iter 102 567104417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63011602 ↔ P 567104417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 63011602 = iter 171 567104417 := by
  decide +kernel
/-- Cell 5 at j = 3418: u = 3 + 3418*64 = 218755, B = 126002962, arrivals 103/119. -/
theorem cell5_arrivals :
    iter 103 126002962 = 1 ∧ iter 119 1134026657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126002962 ↔ P 1134026657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 118, value 2. -/
theorem cell5_meet : iter 118 126002962 = iter 118 1134026657 := by
  decide +kernel
/-- Cell 6 at j = 3418: u = 99 + 3418*128 = 437603, B = 252059410, arrivals 277/166. -/
theorem cell6_arrivals :
    iter 277 252059410 = 1 ∧ iter 166 2268534689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252059410 ↔ P 2268534689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252059410 ≠ iter k 2268534689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3418: u = 35 + 3418*256 = 875043, B = 504024850, arrivals 83/137. -/
theorem cell7_arrivals :
    iter 83 504024850 = 1 ∧ iter 137 4536223649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504024850 ↔ P 4536223649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 504024850 = iter 136 4536223649 := by
  decide +kernel
/-- Cell 8 at j = 3418: u = 419 + 3418*512 = 1750435, B = 1008250642, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1008250642 = 1 ∧ iter 111 9074255777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008250642 ↔ P 9074255777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 574878647. -/
theorem cell8_meet : iter 23 1008250642 = iter 23 9074255777 := by
  decide +kernel
/-- Cell 9 at j = 3418: u = 675 + 3418*1024 = 3500707, B = 2016407314, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2016407314 = 1 ∧ iter 123 18147665825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2016407314 ↔ P 18147665825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 68, value 1025426. -/
theorem cell9_meet : iter 68 2016407314 = iter 68 18147665825 := by
  decide +kernel
/-- Cell 10 at j = 3418: u = 163 + 3418*2048 = 7000227, B = 4032130834, arrivals 94/208. -/
theorem cell10_arrivals :
    iter 94 4032130834 = 1 ∧ iter 208 36289177505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4032130834 ↔ P 36289177505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 4032130834 = iter 207 36289177505 := by
  decide +kernel
/-- Cell 11 at j = 3418: u = 1187 + 3418*4096 = 14001315, B = 8064757522, arrivals 190/171. -/
theorem cell11_arrivals :
    iter 190 8064757522 = 1 ∧ iter 171 72582817697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8064757522 ↔ P 72582817697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8064757522 ≠ iter k 72582817697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3418: u = 7331 + 3418*8192 = 28007587, B = 16132370194, arrivals 199/126. -/
theorem cell12_arrivals :
    iter 199 16132370194 = 1 ∧ iter 126 145191331745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16132370194 ↔ P 145191331745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16132370194 ≠ iter k 145191331745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3418: u = 3235 + 3418*16384 = 56003747, B = 32258158354, arrivals 154/230. -/
theorem cell13_arrivals :
    iter 154 32258158354 = 1 ∧ iter 230 290323425185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32258158354 ↔ P 290323425185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 32258158354 = iter 229 290323425185 := by
  decide +kernel
/-- Cell 14 at j = 3418: u = 11427 + 3418*32768 = 112012451, B = 64519171858, arrivals 155/174. -/
theorem cell14_arrivals :
    iter 155 64519171858 = 1 ∧ iter 174 580672546721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64519171858 ↔ P 580672546721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64519171858 ≠ iter k 580672546721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3418: u = 27811 + 3418*131072 = 448031907, B = 258066378514, arrivals 184/114. -/
theorem cell16_arrivals :
    iter 184 258066378514 = 1 ∧ iter 114 2322597406625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258066378514 ↔ P 2322597406625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 258066378514 = iter 183 2322597406625 := by
  decide +kernel
/-- Cell 17 at j = 3418: u = 224419 + 3418*262144 = 896232611, B = 516229984018, arrivals 177/120. -/
theorem cell17_arrivals :
    iter 177 516229984018 = 1 ∧ iter 120 4646069856161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516229984018 ↔ P 4646069856161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 516229984018 ≠ iter k 4646069856161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3418: u = 93347 + 3418*524288 = 1792109731, B = 1032255205138, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1032255205138 = 1 ∧ iter 148 9290296846241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032255205138 ↔ P 9290296846241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 43156496. -/
theorem cell18_meet : iter 51 1032255205138 = iter 51 9290296846241 := by
  decide +kernel
/-- Cell 28 at j = 3418: u = 409824419 + 3418*452984832 = 1548711980195, B = 892058100592402, arrivals 191/137. -/
theorem cell28_arrivals :
    iter 191 892058100592402 = 1 ∧ iter 137 8028522905331617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892058100592402 ↔ P 8028522905331617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 892058100592402 = iter 190 8028522905331617 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3418: [3, 6, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31506706 ≠ iter k 283560353 ∧
    iter k 252059410 ≠ iter k 2268534689 ∧
    iter k 8064757522 ≠ iter k 72582817697 ∧
    iter k 16132370194 ≠ iter k 145191331745 ∧
    iter k 64519171858 ≠ iter k 580672546721 ∧
    iter k 516229984018 ≠ iter k 4646069856161 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3418
