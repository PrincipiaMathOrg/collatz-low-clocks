set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1405.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1405, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1405 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1405.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1405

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










/-- Cell 0 at j = 1405: u = 0 + 1405*2 = 2810, B = 1618642, arrivals 70/146. -/
theorem cell0_arrivals :
    iter 70 1618642 = 1 ∧ iter 146 14567777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1618642 ↔ P 14567777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1618642 = iter 145 14567777 := by
  decide +kernel
/-- Cell 1 at j = 1405: u = 1 + 1405*4 = 5621, B = 3237778, arrivals 47/174. -/
theorem cell1_arrivals :
    iter 47 3237778 = 1 ∧ iter 174 29140001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3237778 ↔ P 29140001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3237778 ≠ iter k 29140001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1405: u = 7 + 1405*8 = 11247, B = 6478354, arrivals 129/175. -/
theorem cell2_arrivals :
    iter 129 6478354 = 1 ∧ iter 175 58305185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6478354 ↔ P 58305185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 6478354 = iter 174 58305185 := by
  decide +kernel
/-- Cell 3 at j = 1405: u = 11 + 1405*16 = 22491, B = 12954898, arrivals 84/65. -/
theorem cell3_arrivals :
    iter 84 12954898 = 1 ∧ iter 65 116594081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12954898 ↔ P 116594081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12954898 ≠ iter k 116594081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1405: u = 19 + 1405*32 = 44979, B = 25907986, arrivals 150/177. -/
theorem cell4_arrivals :
    iter 150 25907986 = 1 ∧ iter 177 233171873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25907986 ↔ P 233171873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25907986 ≠ iter k 233171873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1405: u = 3 + 1405*64 = 89923, B = 51795730, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 51795730 = 1 ∧ iter 151 466161569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51795730 ↔ P 466161569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 1663085. -/
theorem cell5_meet : iter 43 51795730 = iter 43 466161569 := by
  decide +kernel
/-- Cell 6 at j = 1405: u = 99 + 1405*128 = 179939, B = 103644946, arrivals 87/160. -/
theorem cell6_arrivals :
    iter 87 103644946 = 1 ∧ iter 160 932804513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103644946 ↔ P 932804513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 103644946 ≠ iter k 932804513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1405: u = 35 + 1405*256 = 359715, B = 207195922, arrivals 153/137. -/
theorem cell7_arrivals :
    iter 153 207195922 = 1 ∧ iter 137 1864763297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207195922 ↔ P 1864763297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 207195922 = iter 152 1864763297 := by
  decide +kernel
/-- Cell 8 at j = 1405: u = 419 + 1405*512 = 719779, B = 414592786, arrivals 208/181. -/
theorem cell8_arrivals :
    iter 208 414592786 = 1 ∧ iter 181 3731335073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414592786 ↔ P 3731335073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 414592786 ≠ iter k 3731335073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1405: u = 675 + 1405*1024 = 1439395, B = 829091602, arrivals 71/155. -/
theorem cell9_arrivals :
    iter 71 829091602 = 1 ∧ iter 155 7461824417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829091602 ↔ P 7461824417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 829091602 = iter 154 7461824417 := by
  decide +kernel
/-- Cell 10 at j = 1405: u = 163 + 1405*2048 = 2877603, B = 1657499410, arrivals 183/164. -/
theorem cell10_arrivals :
    iter 183 1657499410 = 1 ∧ iter 164 14917494689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1657499410 ↔ P 14917494689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1657499410 ≠ iter k 14917494689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1405: u = 1187 + 1405*4096 = 5756067, B = 3315494674, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 3315494674 = 1 ∧ iter 184 29839452065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3315494674 ↔ P 29839452065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 1247528. -/
theorem cell11_meet : iter 51 3315494674 = iter 51 29839452065 := by
  decide +kernel
/-- Cell 12 at j = 1405: u = 7331 + 1405*8192 = 11517091, B = 6633844498, arrivals 139/185. -/
theorem cell12_arrivals :
    iter 139 6633844498 = 1 ∧ iter 185 59704600481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6633844498 ↔ P 59704600481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 6633844498 = iter 184 59704600481 := by
  decide +kernel
/-- Cell 13 at j = 1405: u = 3235 + 1405*16384 = 23022755, B = 13261106962, arrivals 140/143. -/
theorem cell13_arrivals :
    iter 140 13261106962 = 1 ∧ iter 143 119349962657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13261106962 ↔ P 119349962657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13261106962 ≠ iter k 119349962657 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1405: u = 11427 + 1405*32768 = 46050467, B = 26525069074, arrivals 168/144. -/
theorem cell14_arrivals :
    iter 168 26525069074 = 1 ∧ iter 144 238725621665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26525069074 ↔ P 238725621665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 26525069074 = iter 167 238725621665 := by
  decide +kernel
/-- Cell 16 at j = 1405: u = 27811 + 1405*131072 = 184183971, B = 106089967378, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 106089967378 = 1 ∧ iter 146 954809706401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106089967378 ↔ P 954809706401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 118, value 1505. -/
theorem cell16_meet : iter 118 106089967378 = iter 118 954809706401 := by
  decide +kernel
/-- Cell 17 at j = 1405: u = 224419 + 1405*262144 = 368536739, B = 212277161746, arrivals 255/179. -/
theorem cell17_arrivals :
    iter 255 212277161746 = 1 ∧ iter 179 1910494455713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212277161746 ↔ P 1910494455713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 212277161746 = iter 254 1910494455713 := by
  decide +kernel
/-- Cell 18 at j = 1405: u = 93347 + 1405*524288 = 736717987, B = 424349560594, arrivals 148/191. -/
theorem cell18_arrivals :
    iter 148 424349560594 = 1 ∧ iter 191 3819146045345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424349560594 ↔ P 3819146045345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 424349560594 ≠ iter k 3819146045345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1405: u = 409824419 + 1405*452984832 = 636853513379, B = 366827623706386, arrivals 196/185. -/
theorem cell28_arrivals :
    iter 196 366827623706386 = 1 ∧ iter 185 3301448613357473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366827623706386 ↔ P 3301448613357473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 366827623706386 ≠ iter k 3301448613357473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1405: [1, 3, 4, 6, 8, 10, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3237778 ≠ iter k 29140001 ∧
    iter k 12954898 ≠ iter k 116594081 ∧
    iter k 25907986 ≠ iter k 233171873 ∧
    iter k 103644946 ≠ iter k 932804513 ∧
    iter k 414592786 ≠ iter k 3731335073 ∧
    iter k 1657499410 ≠ iter k 14917494689 ∧
    iter k 13261106962 ≠ iter k 119349962657 ∧
    iter k 424349560594 ≠ iter k 3819146045345 ∧
    iter k 366827623706386 ≠ iter k 3301448613357473 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1405
