set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3816.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3816, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3816 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3816.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3816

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










/-- Cell 0 at j = 3816: u = 0 + 3816*2 = 7632, B = 4396114, arrivals 81/127. -/
theorem cell0_arrivals :
    iter 81 4396114 = 1 ∧ iter 127 39565025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4396114 ↔ P 39565025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4396114 = iter 126 39565025 := by
  decide +kernel
/-- Cell 1 at j = 3816: u = 1 + 3816*4 = 15265, B = 8792722, arrivals 82/101. -/
theorem cell1_arrivals :
    iter 82 8792722 = 1 ∧ iter 101 79134497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8792722 ↔ P 79134497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8792722 ≠ iter k 79134497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3816: u = 7 + 3816*8 = 30535, B = 17588242, arrivals 140/167. -/
theorem cell2_arrivals :
    iter 140 17588242 = 1 ∧ iter 167 158294177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17588242 ↔ P 158294177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17588242 ≠ iter k 158294177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3816: u = 11 + 3816*16 = 61067, B = 35174674, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 35174674 = 1 ∧ iter 84 316572065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35174674 ↔ P 316572065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 446186. -/
theorem cell3_meet : iter 38 35174674 = iter 38 316572065 := by
  decide +kernel
/-- Cell 4 at j = 3816: u = 19 + 3816*32 = 122131, B = 70347538, arrivals 169/169. -/
theorem cell4_arrivals :
    iter 169 70347538 = 1 ∧ iter 169 633127841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70347538 ↔ P 633127841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 793199. -/
theorem cell4_meet : iter 35 70347538 = iter 35 633127841 := by
  decide +kernel
/-- Cell 5 at j = 3816: u = 3 + 3816*64 = 244227, B = 140674834, arrivals 162/170. -/
theorem cell5_arrivals :
    iter 162 140674834 = 1 ∧ iter 170 1266073505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140674834 ↔ P 1266073505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 140674834 = iter 169 1266073505 := by
  decide +kernel
/-- Cell 6 at j = 3816: u = 99 + 3816*128 = 488547, B = 281403154, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 281403154 = 1 ∧ iter 144 2532628385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281403154 ↔ P 2532628385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 108803. -/
theorem cell6_meet : iter 89 281403154 = iter 89 2532628385 := by
  decide +kernel
/-- Cell 7 at j = 3816: u = 35 + 3816*256 = 976931, B = 562712338, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 562712338 = 1 ∧ iter 91 5064411041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562712338 ↔ P 5064411041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56334773. -/
theorem cell7_meet : iter 16 562712338 = iter 16 5064411041 := by
  decide +kernel
/-- Cell 8 at j = 3816: u = 419 + 3816*512 = 1954211, B = 1125625618, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1125625618 = 1 ∧ iter 108 10130630561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125625618 ↔ P 10130630561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 84517247. -/
theorem cell8_meet : iter 18 1125625618 = iter 18 10130630561 := by
  decide +kernel
/-- Cell 9 at j = 3816: u = 675 + 3816*1024 = 3908259, B = 2251157266, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2251157266 = 1 ∧ iter 147 20260415393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2251157266 ↔ P 20260415393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 71308451. -/
theorem cell9_meet : iter 24 2251157266 = iter 24 20260415393 := by
  decide +kernel
/-- Cell 10 at j = 3816: u = 163 + 3816*2048 = 7815331, B = 4501630738, arrivals 94/175. -/
theorem cell10_arrivals :
    iter 94 4501630738 = 1 ∧ iter 175 40514676641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4501630738 ↔ P 40514676641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4501630738 ≠ iter k 40514676641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3816: u = 1187 + 3816*4096 = 15631523, B = 9003757330, arrivals 149/176. -/
theorem cell11_arrivals :
    iter 149 9003757330 = 1 ∧ iter 176 81033815969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9003757330 ↔ P 81033815969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9003757330 ≠ iter k 81033815969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3816: u = 7331 + 3816*8192 = 31268003, B = 18010369810, arrivals 93/150. -/
theorem cell12_arrivals :
    iter 93 18010369810 = 1 ∧ iter 150 162093328289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18010369810 ↔ P 162093328289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18010369810 ≠ iter k 162093328289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3816: u = 3235 + 3816*16384 = 62524579, B = 36014157586, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 36014157586 = 1 ∧ iter 197 324127418273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36014157586 ↔ P 324127418273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 289090334. -/
theorem cell13_meet : iter 45 36014157586 = iter 45 324127418273 := by
  decide +kernel
/-- Cell 14 at j = 3816: u = 11427 + 3816*32768 = 125054115, B = 72031170322, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 72031170322 = 1 ∧ iter 114 648280532897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72031170322 ↔ P 648280532897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 38071019. -/
theorem cell14_meet : iter 41 72031170322 = iter 41 648280532897 := by
  decide +kernel
/-- Cell 16 at j = 3816: u = 27811 + 3816*131072 = 500198563, B = 288114372370, arrivals 116/181. -/
theorem cell16_arrivals :
    iter 116 288114372370 = 1 ∧ iter 181 2593029351329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288114372370 ↔ P 2593029351329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 288114372370 ≠ iter k 2593029351329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3816: u = 224419 + 3816*262144 = 1000565923, B = 576325971730, arrivals 201/239. -/
theorem cell17_arrivals :
    iter 201 576325971730 = 1 ∧ iter 239 5186933745569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576325971730 ↔ P 5186933745569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 576325971730 = iter 238 5186933745569 := by
  decide +kernel
/-- Cell 18 at j = 3816: u = 93347 + 3816*524288 = 2000776355, B = 1152447180562, arrivals 132/99. -/
theorem cell18_arrivals :
    iter 132 1152447180562 = 1 ∧ iter 99 10372024625057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152447180562 ↔ P 10372024625057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1152447180562 ≠ iter k 10372024625057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3816: u = 409824419 + 3816*452984832 = 1728999943331, B = 995903967358738, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 995903967358738 = 1 ∧ iter 188 8963135706228641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995903967358738 ↔ P 8963135706228641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 148041682094. -/
theorem cell28_meet : iter 46 995903967358738 = iter 46 8963135706228641 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3816: [1, 2, 10, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8792722 ≠ iter k 79134497 ∧
    iter k 17588242 ≠ iter k 158294177 ∧
    iter k 4501630738 ≠ iter k 40514676641 ∧
    iter k 9003757330 ≠ iter k 81033815969 ∧
    iter k 18010369810 ≠ iter k 162093328289 ∧
    iter k 288114372370 ≠ iter k 2593029351329 ∧
    iter k 1152447180562 ≠ iter k 10372024625057 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3816
