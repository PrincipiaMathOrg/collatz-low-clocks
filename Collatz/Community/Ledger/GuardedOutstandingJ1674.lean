set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1674.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1674, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1674 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1674.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1674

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










/-- Cell 0 at j = 1674: u = 0 + 1674*2 = 3348, B = 1928530, arrivals 83/140. -/
theorem cell0_arrivals :
    iter 83 1928530 = 1 ∧ iter 140 17356769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1928530 ↔ P 17356769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1928530 ≠ iter k 17356769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1674: u = 1 + 1674*4 = 6697, B = 3857554, arrivals 84/122. -/
theorem cell1_arrivals :
    iter 84 3857554 = 1 ∧ iter 122 34717985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3857554 ↔ P 34717985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 3857554 = iter 121 34717985 := by
  decide +kernel
/-- Cell 2 at j = 1674: u = 7 + 1674*8 = 13399, B = 7717906, arrivals 142/142. -/
theorem cell2_arrivals :
    iter 142 7717906 = 1 ∧ iter 142 69461153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7717906 ↔ P 69461153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 41303. -/
theorem cell2_meet : iter 44 7717906 = iter 44 69461153 := by
  decide +kernel
/-- Cell 3 at j = 1674: u = 11 + 1674*16 = 26795, B = 15434002, arrivals 116/143. -/
theorem cell3_arrivals :
    iter 116 15434002 = 1 ∧ iter 143 138906017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15434002 ↔ P 138906017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15434002 ≠ iter k 138906017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1674: u = 19 + 1674*32 = 53587, B = 30866194, arrivals 87/90. -/
theorem cell4_arrivals :
    iter 87 30866194 = 1 ∧ iter 90 277795745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30866194 ↔ P 277795745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30866194 ≠ iter k 277795745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1674: u = 3 + 1674*64 = 107139, B = 61712146, arrivals 61/172. -/
theorem cell5_arrivals :
    iter 61 61712146 = 1 ∧ iter 172 555409313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61712146 ↔ P 555409313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61712146 ≠ iter k 555409313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1674: u = 99 + 1674*128 = 214371, B = 123477778, arrivals 165/214. -/
theorem cell6_arrivals :
    iter 165 123477778 = 1 ∧ iter 214 1111300001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123477778 ↔ P 1111300001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 123477778 ≠ iter k 1111300001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1674: u = 35 + 1674*256 = 428579, B = 246861586, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 246861586 = 1 ∧ iter 166 2221754273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246861586 ↔ P 2221754273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 5213117. -/
theorem cell7_meet : iter 23 246861586 = iter 23 2221754273 := by
  decide +kernel
/-- Cell 8 at j = 1674: u = 419 + 1674*512 = 857507, B = 493924114, arrivals 159/156. -/
theorem cell8_arrivals :
    iter 159 493924114 = 1 ∧ iter 156 4445317025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493924114 ↔ P 4445317025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 493924114 ≠ iter k 4445317025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1674: u = 675 + 1674*1024 = 1714851, B = 987754258, arrivals 206/206. -/
theorem cell9_arrivals :
    iter 206 987754258 = 1 ∧ iter 206 8889788321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987754258 ↔ P 8889788321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 11893250. -/
theorem cell9_meet : iter 46 987754258 = iter 46 8889788321 := by
  decide +kernel
/-- Cell 10 at j = 1674: u = 163 + 1674*2048 = 3428515, B = 1974824722, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 1974824722 = 1 ∧ iter 131 17773422497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1974824722 ↔ P 17773422497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 1981523. -/
theorem cell10_meet : iter 48 1974824722 = iter 48 17773422497 := by
  decide +kernel
/-- Cell 11 at j = 1674: u = 1187 + 1674*4096 = 6857891, B = 3950145298, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 3950145298 = 1 ∧ iter 159 35551307681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3950145298 ↔ P 35551307681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 33404663. -/
theorem cell11_meet : iter 37 3950145298 = iter 37 35551307681 := by
  decide +kernel
/-- Cell 12 at j = 1674: u = 7331 + 1674*8192 = 13720739, B = 7903145746, arrivals 133/190. -/
theorem cell12_arrivals :
    iter 133 7903145746 = 1 ∧ iter 190 71128311713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7903145746 ↔ P 71128311713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7903145746 ≠ iter k 71128311713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1674: u = 3235 + 1674*16384 = 27430051, B = 15799709458, arrivals 180/161. -/
theorem cell13_arrivals :
    iter 180 15799709458 = 1 ∧ iter 161 142197385121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15799709458 ↔ P 142197385121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15799709458 ≠ iter k 142197385121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1674: u = 11427 + 1674*32768 = 54865059, B = 31602274066, arrivals 154/181. -/
theorem cell14_arrivals :
    iter 154 31602274066 = 1 ∧ iter 181 284420466593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31602274066 ↔ P 284420466593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31602274066 ≠ iter k 284420466593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1674: u = 27811 + 1674*131072 = 219442339, B = 126398787346, arrivals 156/175. -/
theorem cell16_arrivals :
    iter 156 126398787346 = 1 ∧ iter 175 1137589086113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126398787346 ↔ P 1137589086113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126398787346 ≠ iter k 1137589086113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1674: u = 224419 + 1674*262144 = 439053475, B = 252894801682, arrivals 103/195. -/
theorem cell17_arrivals :
    iter 103 252894801682 = 1 ∧ iter 195 2276053215137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252894801682 ↔ P 2276053215137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 252894801682 = iter 194 2276053215137 := by
  decide +kernel
/-- Cell 18 at j = 1674: u = 93347 + 1674*524288 = 877751459, B = 505584840466, arrivals 158/120. -/
theorem cell18_arrivals :
    iter 158 505584840466 = 1 ∧ iter 120 4550263564193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505584840466 ↔ P 4550263564193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 505584840466 = iter 157 4550263564193 := by
  decide +kernel
/-- Cell 28 at j = 1674: u = 409824419 + 1674*452984832 = 758706433187, B = 437014905515794, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 437014905515794 = 1 ∧ iter 190 3933134149642145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437014905515794 ↔ P 3933134149642145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 304855607. -/
theorem cell28_meet : iter 68 437014905515794 = iter 68 3933134149642145 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1674: [0, 3, 4, 5, 6, 8, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1928530 ≠ iter k 17356769 ∧
    iter k 15434002 ≠ iter k 138906017 ∧
    iter k 30866194 ≠ iter k 277795745 ∧
    iter k 61712146 ≠ iter k 555409313 ∧
    iter k 123477778 ≠ iter k 1111300001 ∧
    iter k 493924114 ≠ iter k 4445317025 ∧
    iter k 7903145746 ≠ iter k 71128311713 ∧
    iter k 15799709458 ≠ iter k 142197385121 ∧
    iter k 31602274066 ≠ iter k 284420466593 ∧
    iter k 126398787346 ≠ iter k 1137589086113 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1674
