set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2441.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2441, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2441 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2441.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2441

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










/-- Cell 0 at j = 2441: u = 0 + 2441*2 = 4882, B = 2812114, arrivals 74/104. -/
theorem cell0_arrivals :
    iter 74 2812114 = 1 ∧ iter 104 25309025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2812114 ↔ P 25309025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 2812114 = iter 103 25309025 := by
  decide +kernel
/-- Cell 1 at j = 2441: u = 1 + 2441*4 = 9765, B = 5624722, arrivals 121/178. -/
theorem cell1_arrivals :
    iter 121 5624722 = 1 ∧ iter 178 50622497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5624722 ↔ P 50622497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5624722 ≠ iter k 50622497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2441: u = 7 + 2441*8 = 19535, B = 11252242, arrivals 76/114. -/
theorem cell2_arrivals :
    iter 76 11252242 = 1 ∧ iter 114 101270177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11252242 ↔ P 101270177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 11252242 = iter 113 101270177 := by
  decide +kernel
/-- Cell 3 at j = 2441: u = 11 + 2441*16 = 39067, B = 22502674, arrivals 180/142. -/
theorem cell3_arrivals :
    iter 180 22502674 = 1 ∧ iter 142 202524065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22502674 ↔ P 202524065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 22502674 = iter 179 202524065 := by
  decide +kernel
/-- Cell 4 at j = 2441: u = 19 + 2441*32 = 78131, B = 45003538, arrivals 108/143. -/
theorem cell4_arrivals :
    iter 108 45003538 = 1 ∧ iter 143 405031841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45003538 ↔ P 405031841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45003538 ≠ iter k 405031841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2441: u = 3 + 2441*64 = 156227, B = 89986834, arrivals 82/79. -/
theorem cell5_arrivals :
    iter 82 89986834 = 1 ∧ iter 79 809881505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89986834 ↔ P 809881505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89986834 ≠ iter k 809881505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2441: u = 99 + 2441*128 = 312547, B = 180027154, arrivals 126/137. -/
theorem cell6_arrivals :
    iter 126 180027154 = 1 ∧ iter 137 1620244385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180027154 ↔ P 1620244385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 180027154 ≠ iter k 1620244385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2441: u = 35 + 2441*256 = 624931, B = 359960338, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 359960338 = 1 ∧ iter 111 3239643041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359960338 ↔ P 3239643041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 54055019. -/
theorem cell7_meet : iter 17 359960338 = iter 17 3239643041 := by
  decide +kernel
/-- Cell 8 at j = 2441: u = 419 + 2441*512 = 1250211, B = 720121618, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 720121618 = 1 ∧ iter 139 6481094561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720121618 ↔ P 6481094561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 40552580. -/
theorem cell8_meet : iter 20 720121618 = iter 20 6481094561 := by
  decide +kernel
/-- Cell 9 at j = 2441: u = 675 + 2441*1024 = 2500259, B = 1440149266, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1440149266 = 1 ∧ iter 148 12961343393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1440149266 ↔ P 12961343393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 40549934. -/
theorem cell9_meet : iter 21 1440149266 = iter 21 12961343393 := by
  decide +kernel
/-- Cell 10 at j = 2441: u = 163 + 2441*2048 = 4999331, B = 2879614738, arrivals 187/87. -/
theorem cell10_arrivals :
    iter 187 2879614738 = 1 ∧ iter 87 25916532641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2879614738 ↔ P 25916532641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2879614738 = iter 186 25916532641 := by
  decide +kernel
/-- Cell 11 at j = 2441: u = 1187 + 2441*4096 = 9999523, B = 5759725330, arrivals 131/99. -/
theorem cell11_arrivals :
    iter 131 5759725330 = 1 ∧ iter 99 51837527969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5759725330 ↔ P 51837527969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 5759725330 = iter 130 51837527969 := by
  decide +kernel
/-- Cell 12 at j = 2441: u = 7331 + 2441*8192 = 20004003, B = 11522305810, arrivals 151/273. -/
theorem cell12_arrivals :
    iter 151 11522305810 = 1 ∧ iter 273 103700752289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11522305810 ↔ P 103700752289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 272, value 2. -/
theorem cell12_meet : iter 272 11522305810 = iter 272 103700752289 := by
  decide +kernel
/-- Cell 13 at j = 2441: u = 3235 + 2441*16384 = 39996579, B = 23038029586, arrivals 133/155. -/
theorem cell13_arrivals :
    iter 133 23038029586 = 1 ∧ iter 155 207342266273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23038029586 ↔ P 207342266273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 23038029586 = iter 154 207342266273 := by
  decide +kernel
/-- Cell 14 at j = 2441: u = 11427 + 2441*32768 = 79998115, B = 46078914322, arrivals 153/191. -/
theorem cell14_arrivals :
    iter 153 46078914322 = 1 ∧ iter 191 414710228897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46078914322 ↔ P 414710228897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 46078914322 = iter 190 414710228897 := by
  decide +kernel
/-- Cell 16 at j = 2441: u = 27811 + 2441*131072 = 319974563, B = 184305348370, arrivals 231/104. -/
theorem cell16_arrivals :
    iter 231 184305348370 = 1 ∧ iter 104 1658748135329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184305348370 ↔ P 1658748135329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 184305348370 ≠ iter k 1658748135329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2441: u = 224419 + 2441*262144 = 640117923, B = 368707923730, arrivals 232/221. -/
theorem cell17_arrivals :
    iter 232 368707923730 = 1 ∧ iter 221 3318371313569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368707923730 ↔ P 3318371313569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 368707923730 ≠ iter k 3318371313569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2441: u = 93347 + 2441*524288 = 1279880355, B = 737211084562, arrivals 106/187. -/
theorem cell18_arrivals :
    iter 106 737211084562 = 1 ∧ iter 187 6634899761057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737211084562 ↔ P 6634899761057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 737211084562 ≠ iter k 6634899761057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2441: u = 409824419 + 2441*452984832 = 1106145799331, B = 637139980414738, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 637139980414738 = 1 ∧ iter 227 5734259823732641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637139980414738 ↔ P 5734259823732641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 299334209285. -/
theorem cell28_meet : iter 38 637139980414738 = iter 38 5734259823732641 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2441: [1, 4, 5, 6, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5624722 ≠ iter k 50622497 ∧
    iter k 45003538 ≠ iter k 405031841 ∧
    iter k 89986834 ≠ iter k 809881505 ∧
    iter k 180027154 ≠ iter k 1620244385 ∧
    iter k 184305348370 ≠ iter k 1658748135329 ∧
    iter k 368707923730 ≠ iter k 3318371313569 ∧
    iter k 737211084562 ≠ iter k 6634899761057 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2441
