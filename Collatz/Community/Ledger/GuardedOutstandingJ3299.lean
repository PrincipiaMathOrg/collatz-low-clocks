set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3299.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3299, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3299 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3299.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3299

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










/-- Cell 0 at j = 3299: u = 0 + 3299*2 = 6598, B = 3800530, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3800530 = 1 ∧ iter 87 34204769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3800530 ↔ P 34204769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 60194. -/
theorem cell0_meet : iter 25 3800530 = iter 25 34204769 := by
  decide +kernel
/-- Cell 1 at j = 3299: u = 1 + 3299*4 = 13197, B = 7601554, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7601554 = 1 ∧ iter 161 68413985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7601554 ↔ P 68413985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 642107. -/
theorem cell1_meet : iter 21 7601554 = iter 21 68413985 := by
  decide +kernel
/-- Cell 2 at j = 3299: u = 7 + 3299*8 = 26399, B = 15205906, arrivals 162/162. -/
theorem cell2_arrivals :
    iter 162 15205906 = 1 ∧ iter 162 136853153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15205906 ↔ P 136853153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 776. -/
theorem cell2_meet : iter 84 15205906 = iter 84 136853153 := by
  decide +kernel
/-- Cell 3 at j = 3299: u = 11 + 3299*16 = 52795, B = 30410002, arrivals 163/90. -/
theorem cell3_arrivals :
    iter 163 30410002 = 1 ∧ iter 90 273690017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30410002 ↔ P 273690017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30410002 ≠ iter k 273690017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3299: u = 19 + 3299*32 = 105587, B = 60818194, arrivals 126/191. -/
theorem cell4_arrivals :
    iter 126 60818194 = 1 ∧ iter 191 547363745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60818194 ↔ P 547363745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60818194 ≠ iter k 547363745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3299: u = 3 + 3299*64 = 211139, B = 121616146, arrivals 287/130. -/
theorem cell5_arrivals :
    iter 287 121616146 = 1 ∧ iter 130 1094545313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121616146 ↔ P 1094545313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121616146 ≠ iter k 1094545313 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3299: u = 99 + 3299*128 = 422371, B = 243285778, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 243285778 = 1 ∧ iter 93 2189572001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243285778 ↔ P 2189572001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 13004561. -/
theorem cell6_meet : iter 28 243285778 = iter 28 2189572001 := by
  decide +kernel
/-- Cell 7 at j = 3299: u = 35 + 3299*256 = 844579, B = 486477586, arrivals 167/205. -/
theorem cell7_arrivals :
    iter 167 486477586 = 1 ∧ iter 205 4378298273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486477586 ↔ P 4378298273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 204, value 2. -/
theorem cell7_meet : iter 204 486477586 = iter 204 4378298273 := by
  decide +kernel
/-- Cell 8 at j = 3299: u = 419 + 3299*512 = 1689507, B = 973156114, arrivals 206/95. -/
theorem cell8_arrivals :
    iter 206 973156114 = 1 ∧ iter 95 8758405025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973156114 ↔ P 8758405025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 973156114 ≠ iter k 8758405025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3299: u = 675 + 3299*1024 = 3378851, B = 1946218258, arrivals 112/207. -/
theorem cell9_arrivals :
    iter 112 1946218258 = 1 ∧ iter 207 17515964321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1946218258 ↔ P 17515964321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1946218258 ≠ iter k 17515964321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3299: u = 163 + 3299*2048 = 6756515, B = 3891752722, arrivals 135/208. -/
theorem cell10_arrivals :
    iter 135 3891752722 = 1 ∧ iter 208 35025774497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3891752722 ↔ P 35025774497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3891752722 ≠ iter k 35025774497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3299: u = 1187 + 3299*4096 = 13513891, B = 7784001298, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7784001298 = 1 ∧ iter 152 70056011681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7784001298 ↔ P 70056011681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 14827556. -/
theorem cell11_meet : iter 55 7784001298 = iter 55 70056011681 := by
  decide +kernel
/-- Cell 12 at j = 3299: u = 7331 + 3299*8192 = 27032739, B = 15570857746, arrivals 153/137. -/
theorem cell12_arrivals :
    iter 153 15570857746 = 1 ∧ iter 137 140137719713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15570857746 ↔ P 140137719713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 15570857746 = iter 152 140137719713 := by
  decide +kernel
/-- Cell 13 at j = 3299: u = 3235 + 3299*16384 = 54054051, B = 31135133458, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 31135133458 = 1 ∧ iter 154 280216201121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31135133458 ↔ P 280216201121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 166617182. -/
theorem cell13_meet : iter 44 31135133458 = iter 44 280216201121 := by
  decide +kernel
/-- Cell 14 at j = 3299: u = 11427 + 3299*32768 = 108113059, B = 62273122066, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 62273122066 = 1 ∧ iter 155 560458098593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62273122066 ↔ P 560458098593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 133450373. -/
theorem cell14_meet : iter 58 62273122066 = iter 58 560458098593 := by
  decide +kernel
/-- Cell 16 at j = 3299: u = 27811 + 3299*131072 = 432434339, B = 249082179346, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 249082179346 = 1 ∧ iter 187 2241739614113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249082179346 ↔ P 2241739614113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 739688888. -/
theorem cell16_meet : iter 29 249082179346 = iter 29 2241739614113 := by
  decide +kernel
/-- Cell 17 at j = 3299: u = 224419 + 3299*262144 = 865037475, B = 498261585682, arrivals 215/188. -/
theorem cell17_arrivals :
    iter 215 498261585682 = 1 ∧ iter 188 4484354271137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498261585682 ↔ P 4484354271137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 498261585682 ≠ iter k 4484354271137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3299: u = 93347 + 3299*524288 = 1729719459, B = 996318408466, arrivals 121/121. -/
theorem cell18_arrivals :
    iter 121 996318408466 = 1 ∧ iter 121 8966865676193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996318408466 ↔ P 8966865676193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 65. -/
theorem cell18_meet : iter 102 996318408466 = iter 102 8966865676193 := by
  decide +kernel
/-- Cell 28 at j = 3299: u = 409824419 + 3299*452984832 = 1494806785187, B = 861008708267794, arrivals 332/332. -/
theorem cell28_arrivals :
    iter 332 861008708267794 = 1 ∧ iter 332 7749078374410145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861008708267794 ↔ P 7749078374410145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 68338104347. -/
theorem cell28_meet : iter 58 861008708267794 = iter 58 7749078374410145 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3299: [3, 4, 5, 8, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30410002 ≠ iter k 273690017 ∧
    iter k 60818194 ≠ iter k 547363745 ∧
    iter k 121616146 ≠ iter k 1094545313 ∧
    iter k 973156114 ≠ iter k 8758405025 ∧
    iter k 1946218258 ≠ iter k 17515964321 ∧
    iter k 3891752722 ≠ iter k 35025774497 ∧
    iter k 498261585682 ≠ iter k 4484354271137 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3299
