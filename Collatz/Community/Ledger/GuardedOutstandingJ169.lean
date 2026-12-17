set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 169.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 169, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 169 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 169.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ169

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










/-- Cell 0 at j = 169: u = 0 + 169*2 = 338, B = 194770, arrivals 51/208. -/
theorem cell0_arrivals :
    iter 51 194770 = 1 ∧ iter 208 1752929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194770 ↔ P 1752929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 194770 ≠ iter k 1752929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 169: u = 1 + 169*4 = 677, B = 390034, arrivals 52/133. -/
theorem cell1_arrivals :
    iter 52 390034 = 1 ∧ iter 133 3510305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390034 ↔ P 3510305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 390034 ≠ iter k 3510305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 169: u = 7 + 169*8 = 1359, B = 782866, arrivals 107/115. -/
theorem cell2_arrivals :
    iter 107 782866 = 1 ∧ iter 115 7045793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782866 ↔ P 7045793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 782866 = iter 114 7045793 := by
  decide +kernel
/-- Cell 3 at j = 169: u = 11 + 169*16 = 2715, B = 1563922, arrivals 119/89. -/
theorem cell3_arrivals :
    iter 119 1563922 = 1 ∧ iter 89 14075297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1563922 ↔ P 14075297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 1563922 = iter 118 14075297 := by
  decide +kernel
/-- Cell 4 at j = 169: u = 19 + 169*32 = 5427, B = 3126034, arrivals 90/74. -/
theorem cell4_arrivals :
    iter 90 3126034 = 1 ∧ iter 74 28134305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3126034 ↔ P 28134305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 2. -/
theorem cell4_meet : iter 89 3126034 = iter 89 28134305 := by
  decide +kernel
/-- Cell 5 at j = 169: u = 3 + 169*64 = 10819, B = 6231826, arrivals 110/148. -/
theorem cell5_arrivals :
    iter 110 6231826 = 1 ∧ iter 148 56086433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6231826 ↔ P 56086433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 6231826 = iter 147 56086433 := by
  decide +kernel
/-- Cell 6 at j = 169: u = 99 + 169*128 = 21731, B = 12517138, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 12517138 = 1 ∧ iter 130 112654241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12517138 ↔ P 112654241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 3171980. -/
theorem cell6_meet : iter 21 12517138 = iter 21 112654241 := by
  decide +kernel
/-- Cell 7 at j = 169: u = 35 + 169*256 = 43299, B = 24940306, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 24940306 = 1 ∧ iter 107 224462753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24940306 ↔ P 224462753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 3745271. -/
theorem cell7_meet : iter 17 24940306 = iter 17 224462753 := by
  decide +kernel
/-- Cell 8 at j = 169: u = 419 + 169*512 = 86947, B = 50081554, arrivals 75/75. -/
theorem cell8_arrivals :
    iter 75 50081554 = 1 ∧ iter 75 450733985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50081554 ↔ P 450733985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 2820269. -/
theorem cell8_meet : iter 20 50081554 = iter 20 450733985 := by
  decide +kernel
/-- Cell 9 at j = 169: u = 675 + 169*1024 = 173731, B = 100069138, arrivals 79/79. -/
theorem cell9_arrivals :
    iter 79 100069138 = 1 ∧ iter 79 900622241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100069138 ↔ P 900622241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 2817623. -/
theorem cell9_meet : iter 21 100069138 = iter 21 900622241 := by
  decide +kernel
/-- Cell 10 at j = 169: u = 163 + 169*2048 = 346275, B = 199454482, arrivals 226/153. -/
theorem cell10_arrivals :
    iter 226 199454482 = 1 ∧ iter 153 1795090337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199454482 ↔ P 1795090337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 199454482 ≠ iter k 1795090337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 169: u = 1187 + 169*4096 = 693411, B = 399404818, arrivals 127/108. -/
theorem cell11_arrivals :
    iter 127 399404818 = 1 ∧ iter 108 3594643361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399404818 ↔ P 3594643361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 399404818 ≠ iter k 3594643361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 169: u = 7331 + 169*8192 = 1391779, B = 801664786, arrivals 79/163. -/
theorem cell12_arrivals :
    iter 79 801664786 = 1 ∧ iter 163 7214983073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801664786 ↔ P 7214983073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 801664786 = iter 162 7214983073 := by
  decide +kernel
/-- Cell 13 at j = 169: u = 3235 + 169*16384 = 2772131, B = 1596747538, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 1596747538 = 1 ∧ iter 129 14370727841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1596747538 ↔ P 14370727841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 95051. -/
theorem cell13_meet : iter 60 1596747538 = iter 60 14370727841 := by
  decide +kernel
/-- Cell 14 at j = 169: u = 11427 + 169*32768 = 5549219, B = 3196350226, arrivals 130/146. -/
theorem cell14_arrivals :
    iter 130 3196350226 = 1 ∧ iter 146 28767152033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3196350226 ↔ P 28767152033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 145, value 2. -/
theorem cell14_meet : iter 145 3196350226 = iter 145 28767152033 := by
  decide +kernel
/-- Cell 16 at j = 169: u = 27811 + 169*131072 = 22178979, B = 12775091986, arrivals 121/216. -/
theorem cell16_arrivals :
    iter 121 12775091986 = 1 ∧ iter 216 114975827873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12775091986 ↔ P 114975827873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 12775091986 ≠ iter k 114975827873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 169: u = 224419 + 169*262144 = 44526755, B = 25647410962, arrivals 206/187. -/
theorem cell17_arrivals :
    iter 206 25647410962 = 1 ∧ iter 187 230826698657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25647410962 ↔ P 230826698657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 25647410962 ≠ iter k 230826698657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 169: u = 93347 + 169*524288 = 88698019, B = 51090059026, arrivals 161/218. -/
theorem cell18_arrivals :
    iter 161 51090059026 = 1 ∧ iter 218 459810531233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51090059026 ↔ P 459810531233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 51090059026 ≠ iter k 459810531233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 169: u = 409824419 + 169*452984832 = 76964261027, B = 44331414351634, arrivals 174/174. -/
theorem cell28_arrivals :
    iter 174 44331414351634 = 1 ∧ iter 174 398982729164705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44331414351634 ↔ P 398982729164705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 13884870170. -/
theorem cell28_meet : iter 37 44331414351634 = iter 37 398982729164705 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 169: [0, 1, 10, 11, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 194770 ≠ iter k 1752929 ∧
    iter k 390034 ≠ iter k 3510305 ∧
    iter k 199454482 ≠ iter k 1795090337 ∧
    iter k 399404818 ≠ iter k 3594643361 ∧
    iter k 12775091986 ≠ iter k 114975827873 ∧
    iter k 25647410962 ≠ iter k 230826698657 ∧
    iter k 51090059026 ≠ iter k 459810531233 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ169
