set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3249.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3249, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3249 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3249.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3249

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










/-- Cell 0 at j = 3249: u = 0 + 3249*2 = 6498, B = 3742930, arrivals 125/90. -/
theorem cell0_arrivals :
    iter 125 3742930 = 1 ∧ iter 90 33686369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3742930 ↔ P 33686369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3742930 ≠ iter k 33686369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3249: u = 1 + 3249*4 = 12997, B = 7486354, arrivals 91/107. -/
theorem cell1_arrivals :
    iter 91 7486354 = 1 ∧ iter 107 67377185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7486354 ↔ P 67377185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 7486354 = iter 106 67377185 := by
  decide +kernel
/-- Cell 2 at j = 3249: u = 7 + 3249*8 = 25999, B = 14975506, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 14975506 = 1 ∧ iter 92 134779553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14975506 ↔ P 134779553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 67619. -/
theorem cell2_meet : iter 49 14975506 = iter 49 134779553 := by
  decide +kernel
/-- Cell 3 at j = 3249: u = 11 + 3249*16 = 51995, B = 29949202, arrivals 109/125. -/
theorem cell3_arrivals :
    iter 109 29949202 = 1 ∧ iter 125 269542817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29949202 ↔ P 269542817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 29949202 = iter 124 269542817 := by
  decide +kernel
/-- Cell 4 at j = 3249: u = 19 + 3249*32 = 103987, B = 59896594, arrivals 202/156. -/
theorem cell4_arrivals :
    iter 202 59896594 = 1 ∧ iter 156 539069345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59896594 ↔ P 539069345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 59896594 = iter 201 539069345 := by
  decide +kernel
/-- Cell 5 at j = 3249: u = 3 + 3249*64 = 207939, B = 119772946, arrivals 95/95. -/
theorem cell5_arrivals :
    iter 95 119772946 = 1 ∧ iter 95 1077956513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119772946 ↔ P 1077956513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 34145732. -/
theorem cell5_meet : iter 24 119772946 = iter 24 1077956513 := by
  decide +kernel
/-- Cell 6 at j = 3249: u = 99 + 3249*128 = 415971, B = 239599378, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 239599378 = 1 ∧ iter 101 2156394401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239599378 ↔ P 2156394401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 22768904. -/
theorem cell6_meet : iter 24 239599378 = iter 24 2156394401 := by
  decide +kernel
/-- Cell 7 at j = 3249: u = 35 + 3249*256 = 831779, B = 479104786, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 479104786 = 1 ∧ iter 167 4311943073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479104786 ↔ P 4311943073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 71946866. -/
theorem cell7_meet : iter 17 479104786 = iter 17 4311943073 := by
  decide +kernel
/-- Cell 8 at j = 3249: u = 419 + 3249*512 = 1663907, B = 958410514, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 958410514 = 1 ∧ iter 114 8625694625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958410514 ↔ P 8625694625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 80957198. -/
theorem cell8_meet : iter 21 958410514 = iter 21 8625694625 := by
  decide +kernel
/-- Cell 9 at j = 3249: u = 675 + 3249*1024 = 3327651, B = 1916727058, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1916727058 = 1 ∧ iter 188 17250543521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1916727058 ↔ P 17250543521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 80953229. -/
theorem cell9_meet : iter 22 1916727058 = iter 22 17250543521 := by
  decide +kernel
/-- Cell 10 at j = 3249: u = 163 + 3249*2048 = 6654115, B = 3832770322, arrivals 135/132. -/
theorem cell10_arrivals :
    iter 135 3832770322 = 1 ∧ iter 132 34494932897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3832770322 ↔ P 34494932897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3832770322 ≠ iter k 34494932897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3249: u = 1187 + 3249*4096 = 13309091, B = 7666036498, arrivals 209/171. -/
theorem cell11_arrivals :
    iter 209 7666036498 = 1 ∧ iter 171 68994328481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7666036498 ↔ P 68994328481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7666036498 = iter 208 68994328481 := by
  decide +kernel
/-- Cell 12 at j = 3249: u = 7331 + 3249*8192 = 26623139, B = 15334928146, arrivals 186/210. -/
theorem cell12_arrivals :
    iter 186 15334928146 = 1 ∧ iter 210 138014353313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15334928146 ↔ P 138014353313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15334928146 = iter 209 138014353313 := by
  decide +kernel
/-- Cell 13 at j = 3249: u = 3235 + 3249*16384 = 53234851, B = 30663274258, arrivals 103/173. -/
theorem cell13_arrivals :
    iter 103 30663274258 = 1 ∧ iter 173 275969468321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30663274258 ↔ P 275969468321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 30663274258 = iter 172 275969468321 := by
  decide +kernel
/-- Cell 14 at j = 3249: u = 11427 + 3249*32768 = 106474659, B = 61329403666, arrivals 166/188. -/
theorem cell14_arrivals :
    iter 166 61329403666 = 1 ∧ iter 188 551964632993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61329403666 ↔ P 551964632993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 61329403666 = iter 187 551964632993 := by
  decide +kernel
/-- Cell 16 at j = 3249: u = 27811 + 3249*131072 = 425880739, B = 245307305746, arrivals 122/141. -/
theorem cell16_arrivals :
    iter 122 245307305746 = 1 ∧ iter 141 2207765751713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245307305746 ↔ P 2207765751713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 245307305746 ≠ iter k 2207765751713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3249: u = 224419 + 3249*262144 = 851930275, B = 490711838482, arrivals 123/196. -/
theorem cell17_arrivals :
    iter 123 490711838482 = 1 ∧ iter 196 4416406546337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490711838482 ↔ P 4416406546337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 490711838482 ≠ iter k 4416406546337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3249: u = 93347 + 3249*524288 = 1703505059, B = 981218914066, arrivals 246/246. -/
theorem cell18_arrivals :
    iter 246 981218914066 = 1 ∧ iter 246 8830970226593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981218914066 ↔ P 8830970226593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 601499. -/
theorem cell18_meet : iter 130 981218914066 = iter 130 8830970226593 := by
  decide +kernel
/-- Cell 28 at j = 3249: u = 409824419 + 3249*452984832 = 1472157543587, B = 847962745106194, arrivals 213/251. -/
theorem cell28_arrivals :
    iter 213 847962745106194 = 1 ∧ iter 251 7631664705955745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847962745106194 ↔ P 7631664705955745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 847962745106194 = iter 250 7631664705955745 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3249: [0, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3742930 ≠ iter k 33686369 ∧
    iter k 3832770322 ≠ iter k 34494932897 ∧
    iter k 245307305746 ≠ iter k 2207765751713 ∧
    iter k 490711838482 ≠ iter k 4416406546337 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3249
