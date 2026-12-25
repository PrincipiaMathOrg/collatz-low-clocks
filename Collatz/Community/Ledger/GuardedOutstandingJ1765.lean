set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1765.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1765, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1765 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1765.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1765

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










/-- Cell 0 at j = 1765: u = 0 + 1765*2 = 3530, B = 2033362, arrivals 148/83. -/
theorem cell0_arrivals :
    iter 148 2033362 = 1 ∧ iter 83 18300257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2033362 ↔ P 18300257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2033362 ≠ iter k 18300257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1765: u = 1 + 1765*4 = 7061, B = 4067218, arrivals 130/160. -/
theorem cell1_arrivals :
    iter 130 4067218 = 1 ∧ iter 160 36604961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4067218 ↔ P 36604961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 159, value 2. -/
theorem cell1_meet : iter 159 4067218 = iter 159 36604961 := by
  decide +kernel
/-- Cell 2 at j = 1765: u = 7 + 1765*8 = 14127, B = 8137234, arrivals 169/169. -/
theorem cell2_arrivals :
    iter 169 8137234 = 1 ∧ iter 169 73235105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8137234 ↔ P 73235105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 72, value 6986. -/
theorem cell2_meet : iter 72 8137234 = iter 72 73235105 := by
  decide +kernel
/-- Cell 3 at j = 1765: u = 11 + 1765*16 = 28251, B = 16272658, arrivals 62/62. -/
theorem cell3_arrivals :
    iter 62 16272658 = 1 ∧ iter 62 146453921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16272658 ↔ P 146453921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 6185504. -/
theorem cell3_meet : iter 22 16272658 = iter 22 146453921 := by
  decide +kernel
/-- Cell 4 at j = 1765: u = 19 + 1765*32 = 56499, B = 32543506, arrivals 152/171. -/
theorem cell4_arrivals :
    iter 152 32543506 = 1 ∧ iter 171 292891553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32543506 ↔ P 292891553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32543506 ≠ iter k 292891553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1765: u = 3 + 1765*64 = 112963, B = 65066770, arrivals 172/145. -/
theorem cell5_arrivals :
    iter 172 65066770 = 1 ∧ iter 145 585600929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65066770 ↔ P 585600929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65066770 ≠ iter k 585600929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1765: u = 99 + 1765*128 = 226019, B = 130187026, arrivals 97/149. -/
theorem cell6_arrivals :
    iter 97 130187026 = 1 ∧ iter 149 1171683233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130187026 ↔ P 1171683233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 130187026 = iter 148 1171683233 := by
  decide +kernel
/-- Cell 7 at j = 1765: u = 35 + 1765*256 = 451875, B = 260280082, arrivals 155/66. -/
theorem cell7_arrivals :
    iter 155 260280082 = 1 ∧ iter 66 2342520737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260280082 ↔ P 2342520737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 260280082 ≠ iter k 2342520737 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1765: u = 419 + 1765*512 = 904099, B = 520761106, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 520761106 = 1 ∧ iter 137 4686849953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520761106 ↔ P 4686849953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 391898. -/
theorem cell8_meet : iter 50 520761106 = iter 50 4686849953 := by
  decide +kernel
/-- Cell 9 at j = 1765: u = 675 + 1765*1024 = 1808035, B = 1041428242, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1041428242 = 1 ∧ iter 138 9372854177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041428242 ↔ P 9372854177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 743924. -/
theorem cell9_meet : iter 58 1041428242 = iter 58 9372854177 := by
  decide +kernel
/-- Cell 10 at j = 1765: u = 163 + 1765*2048 = 3614883, B = 2082172690, arrivals 101/150. -/
theorem cell10_arrivals :
    iter 101 2082172690 = 1 ∧ iter 150 18739554209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2082172690 ↔ P 18739554209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2082172690 ≠ iter k 18739554209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1765: u = 1187 + 1765*4096 = 7230627, B = 4164841234, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 4164841234 = 1 ∧ iter 197 37483571105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4164841234 ↔ P 37483571105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 46960337. -/
theorem cell11_meet : iter 35 4164841234 = iter 35 37483571105 := by
  decide +kernel
/-- Cell 12 at j = 1765: u = 7331 + 1765*8192 = 14466211, B = 8332537618, arrivals 160/179. -/
theorem cell12_arrivals :
    iter 160 8332537618 = 1 ∧ iter 179 74992838561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8332537618 ↔ P 74992838561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8332537618 ≠ iter k 74992838561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1765: u = 3235 + 1765*16384 = 28920995, B = 16658493202, arrivals 104/180. -/
theorem cell13_arrivals :
    iter 104 16658493202 = 1 ∧ iter 180 149926438817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16658493202 ↔ P 149926438817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 16658493202 = iter 179 149926438817 := by
  decide +kernel
/-- Cell 14 at j = 1765: u = 11427 + 1765*32768 = 57846947, B = 33319841554, arrivals 227/227. -/
theorem cell14_arrivals :
    iter 227 33319841554 = 1 ∧ iter 227 299878573985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33319841554 ↔ P 299878573985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 166975652. -/
theorem cell14_meet : iter 33 33319841554 = iter 33 299878573985 := by
  decide +kernel
/-- Cell 16 at j = 1765: u = 27811 + 1765*131072 = 231369891, B = 133269057298, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 133269057298 = 1 ∧ iter 145 1199421515681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133269057298 ↔ P 1199421515681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 104, value 4718. -/
theorem cell16_meet : iter 104 133269057298 = iter 104 1199421515681 := by
  decide +kernel
/-- Cell 17 at j = 1765: u = 224419 + 1765*262144 = 462908579, B = 266635341586, arrivals 249/173. -/
theorem cell17_arrivals :
    iter 249 266635341586 = 1 ∧ iter 173 2399718074273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266635341586 ↔ P 2399718074273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 248, value 2. -/
theorem cell17_meet : iter 248 266635341586 = iter 248 2399718074273 := by
  decide +kernel
/-- Cell 18 at j = 1765: u = 93347 + 1765*524288 = 925461667, B = 533065920274, arrivals 158/250. -/
theorem cell18_arrivals :
    iter 158 533065920274 = 1 ∧ iter 250 4797593282465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533065920274 ↔ P 4797593282465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 249, value 2. -/
theorem cell18_meet : iter 249 533065920274 = iter 249 4797593282465 := by
  decide +kernel
/-- Cell 28 at j = 1765: u = 409824419 + 1765*452984832 = 799928052899, B = 460758558469906, arrivals 263/166. -/
theorem cell28_arrivals :
    iter 263 460758558469906 = 1 ∧ iter 166 4146827026229153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460758558469906 ↔ P 4146827026229153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 460758558469906 ≠ iter k 4146827026229153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1765: [0, 4, 5, 7, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2033362 ≠ iter k 18300257 ∧
    iter k 32543506 ≠ iter k 292891553 ∧
    iter k 65066770 ≠ iter k 585600929 ∧
    iter k 260280082 ≠ iter k 2342520737 ∧
    iter k 2082172690 ≠ iter k 18739554209 ∧
    iter k 8332537618 ≠ iter k 74992838561 ∧
    iter k 460758558469906 ≠ iter k 4146827026229153 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1765
