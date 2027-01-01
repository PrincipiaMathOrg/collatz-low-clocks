set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3046.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3046, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3046 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3046.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3046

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










/-- Cell 0 at j = 3046: u = 0 + 3046*2 = 6092, B = 3509074, arrivals 125/228. -/
theorem cell0_arrivals :
    iter 125 3509074 = 1 ∧ iter 228 31581665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3509074 ↔ P 31581665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3509074 ≠ iter k 31581665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3046: u = 1 + 3046*4 = 12185, B = 7018642, arrivals 118/126. -/
theorem cell1_arrivals :
    iter 118 7018642 = 1 ∧ iter 126 63167777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7018642 ↔ P 63167777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 7018642 = iter 125 63167777 := by
  decide +kernel
/-- Cell 2 at j = 3046: u = 7 + 3046*8 = 24375, B = 14040082, arrivals 103/89. -/
theorem cell2_arrivals :
    iter 103 14040082 = 1 ∧ iter 89 126360737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14040082 ↔ P 126360737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 2. -/
theorem cell2_meet : iter 102 14040082 = iter 102 126360737 := by
  decide +kernel
/-- Cell 3 at j = 3046: u = 11 + 3046*16 = 48747, B = 28078354, arrivals 220/220. -/
theorem cell3_arrivals :
    iter 220 28078354 = 1 ∧ iter 220 252705185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28078354 ↔ P 252705185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 99, value 23186. -/
theorem cell3_meet : iter 99 28078354 = iter 99 252705185 := by
  decide +kernel
/-- Cell 4 at j = 3046: u = 19 + 3046*32 = 97491, B = 56154898, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 56154898 = 1 ∧ iter 94 505394081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56154898 ↔ P 505394081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 1602713. -/
theorem cell4_meet : iter 40 56154898 = iter 40 505394081 := by
  decide +kernel
/-- Cell 5 at j = 3046: u = 3 + 3046*64 = 194947, B = 112289554, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 112289554 = 1 ∧ iter 122 1010605985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112289554 ↔ P 1010605985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 6323420. -/
theorem cell5_meet : iter 20 112289554 = iter 20 1010605985 := by
  decide +kernel
/-- Cell 6 at j = 3046: u = 99 + 3046*128 = 389987, B = 224632594, arrivals 93/139. -/
theorem cell6_arrivals :
    iter 93 224632594 = 1 ∧ iter 139 2021693345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224632594 ↔ P 2021693345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 224632594 = iter 138 2021693345 := by
  decide +kernel
/-- Cell 7 at j = 3046: u = 35 + 3046*256 = 779811, B = 449171218, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 449171218 = 1 ∧ iter 132 4042540961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449171218 ↔ P 4042540961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 46, value 1802783. -/
theorem cell7_meet : iter 46 449171218 = iter 46 4042540961 := by
  decide +kernel
/-- Cell 8 at j = 3046: u = 419 + 3046*512 = 1559971, B = 898543378, arrivals 179/98. -/
theorem cell8_arrivals :
    iter 179 898543378 = 1 ∧ iter 98 8086890401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898543378 ↔ P 8086890401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 898543378 ≠ iter k 8086890401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3046: u = 675 + 3046*1024 = 3119779, B = 1796992786, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1796992786 = 1 ∧ iter 96 16172935073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1796992786 ↔ P 16172935073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 22794581. -/
theorem cell9_meet : iter 38 1796992786 = iter 38 16172935073 := by
  decide +kernel
/-- Cell 10 at j = 3046: u = 163 + 3046*2048 = 6238371, B = 3593301778, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 3593301778 = 1 ∧ iter 127 32339716001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3593301778 ↔ P 32339716001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 98, value 911. -/
theorem cell10_meet : iter 98 3593301778 = iter 98 32339716001 := by
  decide +kernel
/-- Cell 11 at j = 3046: u = 1187 + 3046*4096 = 12477603, B = 7187099410, arrivals 239/166. -/
theorem cell11_arrivals :
    iter 239 7187099410 = 1 ∧ iter 166 64683894689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7187099410 ↔ P 64683894689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7187099410 ≠ iter k 64683894689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3046: u = 7331 + 3046*8192 = 24960163, B = 14377053970, arrivals 99/167. -/
theorem cell12_arrivals :
    iter 99 14377053970 = 1 ∧ iter 167 129393485729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14377053970 ↔ P 129393485729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 14377053970 = iter 166 129393485729 := by
  decide +kernel
/-- Cell 13 at j = 3046: u = 3235 + 3046*16384 = 49908899, B = 28747525906, arrivals 138/168. -/
theorem cell13_arrivals :
    iter 138 28747525906 = 1 ∧ iter 168 258727733153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28747525906 ↔ P 258727733153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 28747525906 = iter 167 258727733153 := by
  decide +kernel
/-- Cell 14 at j = 3046: u = 11427 + 3046*32768 = 99822755, B = 57497906962, arrivals 177/101. -/
theorem cell14_arrivals :
    iter 177 57497906962 = 1 ∧ iter 101 517481162657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57497906962 ↔ P 517481162657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 57497906962 = iter 176 517481162657 := by
  decide +kernel
/-- Cell 16 at j = 3046: u = 27811 + 3046*131072 = 399273123, B = 229981318930, arrivals 133/171. -/
theorem cell16_arrivals :
    iter 133 229981318930 = 1 ∧ iter 171 2069831870369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229981318930 ↔ P 2069831870369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 229981318930 = iter 170 2069831870369 := by
  decide +kernel
/-- Cell 17 at j = 3046: u = 224419 + 3046*262144 = 798715043, B = 460059864850, arrivals 134/188. -/
theorem cell17_arrivals :
    iter 134 460059864850 = 1 ∧ iter 188 4140538783649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460059864850 ↔ P 4140538783649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 460059864850 = iter 187 4140538783649 := by
  decide +kernel
/-- Cell 18 at j = 3046: u = 93347 + 3046*524288 = 1597074595, B = 919914966802, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 919914966802 = 1 ∧ iter 135 8279234701217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919914966802 ↔ P 8279234701217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 320861. -/
theorem cell18_meet : iter 69 919914966802 = iter 69 8279234701217 := by
  decide +kernel
/-- Cell 28 at j = 3046: u = 409824419 + 3046*452984832 = 1380201622691, B = 794996134670098, arrivals 178/308. -/
theorem cell28_arrivals :
    iter 178 794996134670098 = 1 ∧ iter 308 7154965212030881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794996134670098 ↔ P 7154965212030881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 307, value 2. -/
theorem cell28_meet : iter 307 794996134670098 = iter 307 7154965212030881 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3046: [0, 8, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3509074 ≠ iter k 31581665 ∧
    iter k 898543378 ≠ iter k 8086890401 ∧
    iter k 7187099410 ≠ iter k 64683894689 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3046
