set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3079.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3079, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3079 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3079.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3079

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










/-- Cell 0 at j = 3079: u = 0 + 3079*2 = 6158, B = 3547090, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 3547090 = 1 ∧ iter 82 31923809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3547090 ↔ P 31923809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 70, value 452. -/
theorem cell0_meet : iter 70 3547090 = iter 70 31923809 := by
  decide +kernel
/-- Cell 1 at j = 3079: u = 1 + 3079*4 = 12317, B = 7094674, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 7094674 = 1 ∧ iter 83 63852065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7094674 ↔ P 63852065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 452. -/
theorem cell1_meet : iter 71 7094674 = iter 71 63852065 := by
  decide +kernel
/-- Cell 2 at j = 3079: u = 7 + 3079*8 = 24639, B = 14192146, arrivals 127/116. -/
theorem cell2_arrivals :
    iter 127 14192146 = 1 ∧ iter 116 127729313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14192146 ↔ P 127729313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14192146 ≠ iter k 127729313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3079: u = 11 + 3079*16 = 49275, B = 28382482, arrivals 101/117. -/
theorem cell3_arrivals :
    iter 101 28382482 = 1 ∧ iter 117 255442337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28382482 ↔ P 255442337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 28382482 = iter 116 255442337 := by
  decide +kernel
/-- Cell 4 at j = 3079: u = 19 + 3079*32 = 98547, B = 56763154, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 56763154 = 1 ∧ iter 118 510868385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56763154 ↔ P 510868385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 6851. -/
theorem cell4_meet : iter 78 56763154 = iter 78 510868385 := by
  decide +kernel
/-- Cell 5 at j = 3079: u = 3 + 3079*64 = 197059, B = 113506066, arrivals 87/168. -/
theorem cell5_arrivals :
    iter 87 113506066 = 1 ∧ iter 168 1021554593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113506066 ↔ P 1021554593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113506066 ≠ iter k 1021554593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3079: u = 99 + 3079*128 = 394211, B = 227065618, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 227065618 = 1 ∧ iter 131 2043590561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227065618 ↔ P 2043590561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 48550124. -/
theorem cell6_meet : iter 26 227065618 = iter 26 2043590561 := by
  decide +kernel
/-- Cell 7 at j = 3079: u = 35 + 3079*256 = 788259, B = 454037266, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 454037266 = 1 ∧ iter 89 4086335393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454037266 ↔ P 4086335393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 14382245. -/
theorem cell7_meet : iter 24 454037266 = iter 24 4086335393 := by
  decide +kernel
/-- Cell 8 at j = 3079: u = 419 + 3079*512 = 1576867, B = 908275474, arrivals 68/133. -/
theorem cell8_arrivals :
    iter 68 908275474 = 1 ∧ iter 133 8174479265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908275474 ↔ P 8174479265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 908275474 ≠ iter k 8174479265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3079: u = 675 + 3079*1024 = 3153571, B = 1816456978, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1816456978 = 1 ∧ iter 107 16348112801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1816456978 ↔ P 16348112801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 1920125. -/
theorem cell9_meet : iter 40 1816456978 = iter 40 16348112801 := by
  decide +kernel
/-- Cell 10 at j = 3079: u = 163 + 3079*2048 = 6305955, B = 3632230162, arrivals 70/265. -/
theorem cell10_arrivals :
    iter 70 3632230162 = 1 ∧ iter 265 32690071457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3632230162 ↔ P 32690071457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3632230162 ≠ iter k 32690071457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3079: u = 1187 + 3079*4096 = 12612771, B = 7264956178, arrivals 201/220. -/
theorem cell11_arrivals :
    iter 201 7264956178 = 1 ∧ iter 220 65384605601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7264956178 ↔ P 65384605601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7264956178 ≠ iter k 65384605601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3079: u = 7331 + 3079*8192 = 25230499, B = 14532767506, arrivals 137/137. -/
theorem cell12_arrivals :
    iter 137 14532767506 = 1 ∧ iter 137 130794907553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14532767506 ↔ P 130794907553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 34, value 12138005. -/
theorem cell12_meet : iter 34 14532767506 = iter 34 130794907553 := by
  decide +kernel
/-- Cell 13 at j = 3079: u = 3235 + 3079*16384 = 50449571, B = 29058952978, arrivals 203/176. -/
theorem cell13_arrivals :
    iter 203 29058952978 = 1 ∧ iter 176 261530576801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29058952978 ↔ P 261530576801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29058952978 ≠ iter k 261530576801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3079: u = 11427 + 3079*32768 = 100904099, B = 58120761106, arrivals 177/196. -/
theorem cell14_arrivals :
    iter 177 58120761106 = 1 ∧ iter 196 523086849953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58120761106 ↔ P 523086849953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58120761106 ≠ iter k 523086849953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3079: u = 27811 + 3079*131072 = 403598499, B = 232472735506, arrivals 130/98. -/
theorem cell16_arrivals :
    iter 130 232472735506 = 1 ∧ iter 98 2092254619553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232472735506 ↔ P 2092254619553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 232472735506 = iter 129 2092254619553 := by
  decide +kernel
/-- Cell 17 at j = 3079: u = 224419 + 3079*262144 = 807365795, B = 465042698002, arrivals 131/142. -/
theorem cell17_arrivals :
    iter 131 465042698002 = 1 ∧ iter 142 4185384282017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465042698002 ↔ P 4185384282017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 465042698002 ≠ iter k 4185384282017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3079: u = 93347 + 3079*524288 = 1614376099, B = 929880633106, arrivals 181/273. -/
theorem cell18_arrivals :
    iter 181 929880633106 = 1 ∧ iter 273 8368925697953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929880633106 ↔ P 8368925697953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 929880633106 = iter 272 8368925697953 := by
  decide +kernel
/-- Cell 28 at j = 3079: u = 409824419 + 3079*452984832 = 1395150122147, B = 803606470356754, arrivals 121/148. -/
theorem cell28_arrivals :
    iter 121 803606470356754 = 1 ∧ iter 148 7232458233210785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803606470356754 ↔ P 7232458233210785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 803606470356754 ≠ iter k 7232458233210785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3079: [2, 5, 8, 10, 11, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14192146 ≠ iter k 127729313 ∧
    iter k 113506066 ≠ iter k 1021554593 ∧
    iter k 908275474 ≠ iter k 8174479265 ∧
    iter k 3632230162 ≠ iter k 32690071457 ∧
    iter k 7264956178 ≠ iter k 65384605601 ∧
    iter k 29058952978 ≠ iter k 261530576801 ∧
    iter k 58120761106 ≠ iter k 523086849953 ∧
    iter k 465042698002 ≠ iter k 4185384282017 ∧
    iter k 803606470356754 ≠ iter k 7232458233210785 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3079
