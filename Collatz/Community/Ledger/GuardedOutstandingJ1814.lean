set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1814.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1814, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1814 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1814.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1814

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










/-- Cell 0 at j = 1814: u = 0 + 1814*2 = 3628, B = 2089810, arrivals 91/137. -/
theorem cell0_arrivals :
    iter 91 2089810 = 1 ∧ iter 137 18808289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2089810 ↔ P 18808289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2089810 = iter 136 18808289 := by
  decide +kernel
/-- Cell 1 at j = 1814: u = 1 + 1814*4 = 7257, B = 4180114, arrivals 111/111. -/
theorem cell1_arrivals :
    iter 111 4180114 = 1 ∧ iter 111 37621025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4180114 ↔ P 37621025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 418484. -/
theorem cell1_meet : iter 16 4180114 = iter 16 37621025 := by
  decide +kernel
/-- Cell 2 at j = 1814: u = 7 + 1814*8 = 14519, B = 8363026, arrivals 131/104. -/
theorem cell2_arrivals :
    iter 131 8363026 = 1 ∧ iter 104 75267233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8363026 ↔ P 75267233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8363026 ≠ iter k 75267233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1814: u = 11 + 1814*16 = 29035, B = 16724242, arrivals 124/78. -/
theorem cell3_arrivals :
    iter 124 16724242 = 1 ∧ iter 78 150518177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16724242 ↔ P 150518177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 16724242 = iter 123 150518177 := by
  decide +kernel
/-- Cell 4 at j = 1814: u = 19 + 1814*32 = 58067, B = 33446674, arrivals 179/125. -/
theorem cell4_arrivals :
    iter 179 33446674 = 1 ∧ iter 125 301020065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33446674 ↔ P 301020065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 33446674 = iter 178 301020065 := by
  decide +kernel
/-- Cell 5 at j = 1814: u = 3 + 1814*64 = 116099, B = 66873106, arrivals 107/172. -/
theorem cell5_arrivals :
    iter 107 66873106 = 1 ∧ iter 172 601857953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66873106 ↔ P 601857953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66873106 ≠ iter k 601857953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1814: u = 99 + 1814*128 = 232291, B = 133799698, arrivals 127/97. -/
theorem cell6_arrivals :
    iter 127 133799698 = 1 ∧ iter 97 1204197281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133799698 ↔ P 1204197281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 133799698 = iter 126 1204197281 := by
  decide +kernel
/-- Cell 7 at j = 1814: u = 35 + 1814*256 = 464419, B = 267505426, arrivals 182/98. -/
theorem cell7_arrivals :
    iter 182 267505426 = 1 ∧ iter 98 2407548833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267505426 ↔ P 2407548833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 181, value 2. -/
theorem cell7_meet : iter 181 267505426 = iter 181 2407548833 := by
  decide +kernel
/-- Cell 8 at j = 1814: u = 419 + 1814*512 = 929187, B = 535211794, arrivals 99/156. -/
theorem cell8_arrivals :
    iter 99 535211794 = 1 ∧ iter 156 4816906145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535211794 ↔ P 4816906145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 535211794 ≠ iter k 4816906145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1814: u = 675 + 1814*1024 = 1858211, B = 1070329618, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1070329618 = 1 ∧ iter 127 9632966561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070329618 ↔ P 9632966561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 40730906. -/
theorem cell9_meet : iter 38 1070329618 = iter 38 9632966561 := by
  decide +kernel
/-- Cell 10 at j = 1814: u = 163 + 1814*2048 = 3715235, B = 2139975442, arrivals 185/158. -/
theorem cell10_arrivals :
    iter 185 2139975442 = 1 ∧ iter 158 19259778977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2139975442 ↔ P 19259778977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2139975442 ≠ iter k 19259778977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1814: u = 1187 + 1814*4096 = 7431331, B = 4280446738, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 4280446738 = 1 ∧ iter 102 38524020641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4280446738 ↔ P 38524020641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 19067195. -/
theorem cell11_meet : iter 30 4280446738 = iter 30 38524020641 := by
  decide +kernel
/-- Cell 12 at j = 1814: u = 7331 + 1814*8192 = 14867619, B = 8563748626, arrivals 263/103. -/
theorem cell12_arrivals :
    iter 263 8563748626 = 1 ∧ iter 103 77073737633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8563748626 ↔ P 77073737633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 262, value 2. -/
theorem cell12_meet : iter 262 8563748626 = iter 262 77073737633 := by
  decide +kernel
/-- Cell 13 at j = 1814: u = 3235 + 1814*16384 = 29723811, B = 17120915218, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 17120915218 = 1 ∧ iter 153 154088236961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17120915218 ↔ P 154088236961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 27147026. -/
theorem cell13_meet : iter 41 17120915218 = iter 41 154088236961 := by
  decide +kernel
/-- Cell 14 at j = 1814: u = 11427 + 1814*32768 = 59452579, B = 34244685586, arrivals 143/154. -/
theorem cell14_arrivals :
    iter 143 34244685586 = 1 ∧ iter 154 308202170273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34244685586 ↔ P 308202170273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34244685586 ≠ iter k 308202170273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1814: u = 27811 + 1814*131072 = 237792419, B = 136968433426, arrivals 218/156. -/
theorem cell16_arrivals :
    iter 218 136968433426 = 1 ∧ iter 156 1232715900833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136968433426 ↔ P 1232715900833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 136968433426 = iter 217 1232715900833 := by
  decide +kernel
/-- Cell 17 at j = 1814: u = 224419 + 1814*262144 = 475753635, B = 274034093842, arrivals 135/230. -/
theorem cell17_arrivals :
    iter 135 274034093842 = 1 ∧ iter 230 2466306844577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274034093842 ↔ P 2466306844577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 274034093842 ≠ iter k 2466306844577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1814: u = 93347 + 1814*524288 = 951151779, B = 547863424786, arrivals 158/158. -/
theorem cell18_arrivals :
    iter 158 547863424786 = 1 ∧ iter 158 4930770823073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547863424786 ↔ P 4930770823073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 1649164151. -/
theorem cell18_meet : iter 48 547863424786 = iter 48 4930770823073 := by
  decide +kernel
/-- Cell 28 at j = 1814: u = 409824419 + 1814*452984832 = 822124309667, B = 473543602368274, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 473543602368274 = 1 ∧ iter 217 4261892421314465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473543602368274 ↔ P 4261892421314465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 176978. -/
theorem cell28_meet : iter 128 473543602368274 = iter 128 4261892421314465 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1814: [2, 5, 8, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8363026 ≠ iter k 75267233 ∧
    iter k 66873106 ≠ iter k 601857953 ∧
    iter k 535211794 ≠ iter k 4816906145 ∧
    iter k 2139975442 ≠ iter k 19259778977 ∧
    iter k 34244685586 ≠ iter k 308202170273 ∧
    iter k 274034093842 ≠ iter k 2466306844577 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1814
