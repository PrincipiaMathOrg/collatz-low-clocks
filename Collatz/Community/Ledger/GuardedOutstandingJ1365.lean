set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1365.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1365, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1365 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1365.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1365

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










/-- Cell 0 at j = 1365: u = 0 + 1365*2 = 2730, B = 1572562, arrivals 54/146. -/
theorem cell0_arrivals :
    iter 54 1572562 = 1 ∧ iter 146 14153057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1572562 ↔ P 14153057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1572562 = iter 145 14153057 := by
  decide +kernel
/-- Cell 1 at j = 1365: u = 1 + 1365*4 = 5461, B = 3145618, arrivals 109/117. -/
theorem cell1_arrivals :
    iter 109 3145618 = 1 ∧ iter 117 28310561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3145618 ↔ P 28310561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 3145618 = iter 116 28310561 := by
  decide +kernel
/-- Cell 2 at j = 1365: u = 7 + 1365*8 = 10927, B = 6294034, arrivals 72/175. -/
theorem cell2_arrivals :
    iter 72 6294034 = 1 ∧ iter 175 56646305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6294034 ↔ P 56646305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6294034 ≠ iter k 56646305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1365: u = 11 + 1365*16 = 21851, B = 12586258, arrivals 176/130. -/
theorem cell3_arrivals :
    iter 176 12586258 = 1 ∧ iter 130 113276321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12586258 ↔ P 113276321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 12586258 = iter 175 113276321 := by
  decide +kernel
/-- Cell 4 at j = 1365: u = 19 + 1365*32 = 43699, B = 25170706, arrivals 150/120. -/
theorem cell4_arrivals :
    iter 150 25170706 = 1 ∧ iter 120 226536353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25170706 ↔ P 226536353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 25170706 = iter 149 226536353 := by
  decide +kernel
/-- Cell 5 at j = 1365: u = 3 + 1365*64 = 87363, B = 50321170, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 50321170 = 1 ∧ iter 121 452890529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50321170 ↔ P 452890529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 43193. -/
theorem cell5_meet : iter 72 50321170 = iter 72 452890529 := by
  decide +kernel
/-- Cell 6 at j = 1365: u = 99 + 1365*128 = 174819, B = 100695826, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 100695826 = 1 ∧ iter 95 906262433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100695826 ↔ P 906262433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 77, value 101. -/
theorem cell6_meet : iter 77 100695826 = iter 77 906262433 := by
  decide +kernel
/-- Cell 7 at j = 1365: u = 35 + 1365*256 = 349475, B = 201297682, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 201297682 = 1 ∧ iter 161 1811679137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201297682 ↔ P 1811679137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 672509. -/
theorem cell7_meet : iter 32 201297682 = iter 32 1811679137 := by
  decide +kernel
/-- Cell 8 at j = 1365: u = 419 + 1365*512 = 699299, B = 402796306, arrivals 97/127. -/
theorem cell8_arrivals :
    iter 97 402796306 = 1 ∧ iter 127 3625166753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402796306 ↔ P 3625166753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 402796306 = iter 126 3625166753 := by
  decide +kernel
/-- Cell 9 at j = 1365: u = 675 + 1365*1024 = 1398435, B = 805498642, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 805498642 = 1 ∧ iter 125 7249487777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805498642 ↔ P 7249487777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 17010173. -/
theorem cell9_meet : iter 23 805498642 = iter 23 7249487777 := by
  decide +kernel
/-- Cell 10 at j = 1365: u = 163 + 1365*2048 = 2795683, B = 1610313490, arrivals 126/156. -/
theorem cell10_arrivals :
    iter 126 1610313490 = 1 ∧ iter 156 14492821409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1610313490 ↔ P 14492821409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1610313490 = iter 155 14492821409 := by
  decide +kernel
/-- Cell 11 at j = 1365: u = 1187 + 1365*4096 = 5592227, B = 3221122834, arrivals 165/127. -/
theorem cell11_arrivals :
    iter 165 3221122834 = 1 ∧ iter 127 28990105505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3221122834 ↔ P 28990105505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 3221122834 = iter 164 28990105505 := by
  decide +kernel
/-- Cell 12 at j = 1365: u = 7331 + 1365*8192 = 11189411, B = 6445100818, arrivals 166/120. -/
theorem cell12_arrivals :
    iter 166 6445100818 = 1 ∧ iter 120 58005907361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6445100818 ↔ P 58005907361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6445100818 = iter 165 58005907361 := by
  decide +kernel
/-- Cell 13 at j = 1365: u = 3235 + 1365*16384 = 22367395, B = 12883619602, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 12883619602 = 1 ∧ iter 121 115952576417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12883619602 ↔ P 115952576417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 12105686. -/
theorem cell13_meet : iter 37 12883619602 = iter 37 115952576417 := by
  decide +kernel
/-- Cell 14 at j = 1365: u = 11427 + 1365*32768 = 44739747, B = 25770094354, arrivals 133/309. -/
theorem cell14_arrivals :
    iter 133 25770094354 = 1 ∧ iter 309 231930849185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25770094354 ↔ P 231930849185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 308, value 2. -/
theorem cell14_meet : iter 308 25770094354 = iter 308 231930849185 := by
  decide +kernel
/-- Cell 16 at j = 1365: u = 27811 + 1365*131072 = 178941091, B = 103070068498, arrivals 189/135. -/
theorem cell16_arrivals :
    iter 189 103070068498 = 1 ∧ iter 135 927630616481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103070068498 ↔ P 927630616481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 103070068498 = iter 188 927630616481 := by
  decide +kernel
/-- Cell 17 at j = 1365: u = 224419 + 1365*262144 = 358050979, B = 206237363986, arrivals 209/133. -/
theorem cell17_arrivals :
    iter 209 206237363986 = 1 ∧ iter 133 1856136275873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206237363986 ↔ P 1856136275873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 206237363986 = iter 208 1856136275873 := by
  decide +kernel
/-- Cell 18 at j = 1365: u = 93347 + 1365*524288 = 715746467, B = 412269965074, arrivals 134/191. -/
theorem cell18_arrivals :
    iter 134 412269965074 = 1 ∧ iter 191 3710429685665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412269965074 ↔ P 3710429685665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 412269965074 ≠ iter k 3710429685665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1365: u = 409824419 + 1365*452984832 = 618734120099, B = 356390853177106, arrivals 196/191. -/
theorem cell28_arrivals :
    iter 196 356390853177106 = 1 ∧ iter 191 3207517678593953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356390853177106 ↔ P 3207517678593953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 356390853177106 ≠ iter k 3207517678593953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1365: [2, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6294034 ≠ iter k 56646305 ∧
    iter k 412269965074 ≠ iter k 3710429685665 ∧
    iter k 356390853177106 ≠ iter k 3207517678593953 :=
  ⟨cell2_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1365
