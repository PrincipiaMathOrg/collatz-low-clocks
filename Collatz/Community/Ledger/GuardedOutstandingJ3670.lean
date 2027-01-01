set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3670.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3670, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3670 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3670.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3670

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










/-- Cell 0 at j = 3670: u = 0 + 3670*2 = 7340, B = 4227922, arrivals 279/157. -/
theorem cell0_arrivals :
    iter 279 4227922 = 1 ∧ iter 157 38051297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4227922 ↔ P 38051297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 278, value 2. -/
theorem cell0_meet : iter 278 4227922 = iter 278 38051297 := by
  decide +kernel
/-- Cell 1 at j = 3670: u = 1 + 3670*4 = 14681, B = 8456338, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8456338 = 1 ∧ iter 120 76107041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8456338 ↔ P 76107041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 1269884. -/
theorem cell1_meet : iter 17 8456338 = iter 17 76107041 := by
  decide +kernel
/-- Cell 2 at j = 3670: u = 7 + 3670*8 = 29367, B = 16915474, arrivals 102/186. -/
theorem cell2_arrivals :
    iter 102 16915474 = 1 ∧ iter 186 152239265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16915474 ↔ P 152239265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 16915474 = iter 185 152239265 := by
  decide +kernel
/-- Cell 3 at j = 3670: u = 11 + 3670*16 = 58731, B = 33829138, arrivals 160/106. -/
theorem cell3_arrivals :
    iter 160 33829138 = 1 ∧ iter 106 304462241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33829138 ↔ P 304462241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33829138 = iter 159 304462241 := by
  decide +kernel
/-- Cell 4 at j = 3670: u = 19 + 3670*32 = 117459, B = 67656466, arrivals 123/180. -/
theorem cell4_arrivals :
    iter 123 67656466 = 1 ∧ iter 180 608908193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67656466 ↔ P 608908193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67656466 ≠ iter k 608908193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3670: u = 3 + 3670*64 = 234883, B = 135292690, arrivals 92/124. -/
theorem cell5_arrivals :
    iter 92 135292690 = 1 ∧ iter 124 1217634209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135292690 ↔ P 1217634209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 135292690 = iter 123 1217634209 := by
  decide +kernel
/-- Cell 6 at j = 3670: u = 99 + 3670*128 = 469859, B = 270638866, arrivals 93/163. -/
theorem cell6_arrivals :
    iter 93 270638866 = 1 ∧ iter 163 2435749793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270638866 ↔ P 2435749793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 270638866 = iter 162 2435749793 := by
  decide +kernel
/-- Cell 7 at j = 3670: u = 35 + 3670*256 = 939555, B = 541183762, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 541183762 = 1 ∧ iter 126 4870653857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541183762 ↔ P 4870653857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 102, value 692. -/
theorem cell7_meet : iter 102 541183762 = iter 102 4870653857 := by
  decide +kernel
/-- Cell 8 at j = 3670: u = 419 + 3670*512 = 1879459, B = 1082568466, arrivals 179/119. -/
theorem cell8_arrivals :
    iter 179 1082568466 = 1 ∧ iter 119 9743116193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082568466 ↔ P 9743116193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 1082568466 = iter 178 9743116193 := by
  decide +kernel
/-- Cell 9 at j = 3670: u = 675 + 3670*1024 = 3758755, B = 2165042962, arrivals 204/128. -/
theorem cell9_arrivals :
    iter 204 2165042962 = 1 ∧ iter 128 19485386657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2165042962 ↔ P 19485386657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 2165042962 = iter 203 19485386657 := by
  decide +kernel
/-- Cell 10 at j = 3670: u = 163 + 3670*2048 = 7516323, B = 4329402130, arrivals 129/167. -/
theorem cell10_arrivals :
    iter 129 4329402130 = 1 ∧ iter 167 38964619169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4329402130 ↔ P 38964619169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4329402130 = iter 166 38964619169 := by
  decide +kernel
/-- Cell 11 at j = 3670: u = 1187 + 3670*4096 = 15033507, B = 8659300114, arrivals 111/206. -/
theorem cell11_arrivals :
    iter 111 8659300114 = 1 ∧ iter 206 77933701025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8659300114 ↔ P 77933701025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8659300114 ≠ iter k 77933701025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3670: u = 7331 + 3670*8192 = 30071971, B = 17321455378, arrivals 85/196. -/
theorem cell12_arrivals :
    iter 85 17321455378 = 1 ∧ iter 196 155893098401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17321455378 ↔ P 155893098401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17321455378 ≠ iter k 155893098401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3670: u = 3235 + 3670*16384 = 60132515, B = 34636328722, arrivals 170/116. -/
theorem cell13_arrivals :
    iter 170 34636328722 = 1 ∧ iter 116 311726958497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34636328722 ↔ P 311726958497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 34636328722 = iter 169 311726958497 := by
  decide +kernel
/-- Cell 14 at j = 3670: u = 11427 + 3670*32768 = 120269987, B = 69275512594, arrivals 133/209. -/
theorem cell14_arrivals :
    iter 133 69275512594 = 1 ∧ iter 209 623479613345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69275512594 ↔ P 623479613345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 69275512594 = iter 208 623479613345 := by
  decide +kernel
/-- Cell 16 at j = 3670: u = 27811 + 3670*131072 = 481062051, B = 277091741458, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 277091741458 = 1 ∧ iter 135 2493825673121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277091741458 ↔ P 2493825673121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 113, value 173. -/
theorem cell16_meet : iter 113 277091741458 = iter 113 2493825673121 := by
  decide +kernel
/-- Cell 17 at j = 3670: u = 224419 + 3670*262144 = 962292899, B = 554280709906, arrivals 136/231. -/
theorem cell17_arrivals :
    iter 136 554280709906 = 1 ∧ iter 231 4988526389153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554280709906 ↔ P 4988526389153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 554280709906 ≠ iter k 4988526389153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3670: u = 93347 + 3670*524288 = 1924230307, B = 1108356656914, arrivals 121/159. -/
theorem cell18_arrivals :
    iter 121 1108356656914 = 1 ∧ iter 159 9975209912225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108356656914 ↔ P 9975209912225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 1108356656914 = iter 158 9975209912225 := by
  decide +kernel
/-- Cell 28 at j = 3670: u = 409824419 + 3670*452984832 = 1662864157859, B = 957809754926866, arrivals 194/229. -/
theorem cell28_arrivals :
    iter 194 957809754926866 = 1 ∧ iter 229 8620287794341793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957809754926866 ↔ P 8620287794341793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 957809754926866 ≠ iter k 8620287794341793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3670: [4, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 67656466 ≠ iter k 608908193 ∧
    iter k 8659300114 ≠ iter k 77933701025 ∧
    iter k 17321455378 ≠ iter k 155893098401 ∧
    iter k 554280709906 ≠ iter k 4988526389153 ∧
    iter k 957809754926866 ≠ iter k 8620287794341793 :=
  ⟨cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3670
