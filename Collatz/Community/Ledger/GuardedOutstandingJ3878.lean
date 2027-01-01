set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3878.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3878, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3878 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3878.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3878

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










/-- Cell 0 at j = 3878: u = 0 + 3878*2 = 7756, B = 4467538, arrivals 81/81. -/
theorem cell0_arrivals :
    iter 81 4467538 = 1 ∧ iter 81 40207841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4467538 ↔ P 40207841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 59, value 533. -/
theorem cell0_meet : iter 59 4467538 = iter 59 40207841 := by
  decide +kernel
/-- Cell 1 at j = 3878: u = 1 + 3878*4 = 15513, B = 8935570, arrivals 93/82. -/
theorem cell1_arrivals :
    iter 93 8935570 = 1 ∧ iter 82 80420129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8935570 ↔ P 80420129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8935570 ≠ iter k 80420129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3878: u = 7 + 3878*8 = 31031, B = 17873938, arrivals 83/132. -/
theorem cell2_arrivals :
    iter 83 17873938 = 1 ∧ iter 132 160865441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17873938 ↔ P 160865441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17873938 ≠ iter k 160865441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3878: u = 11 + 3878*16 = 62059, B = 35746066, arrivals 160/225. -/
theorem cell3_arrivals :
    iter 160 35746066 = 1 ∧ iter 225 321714593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35746066 ↔ P 321714593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35746066 ≠ iter k 321714593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3878: u = 19 + 3878*32 = 124115, B = 71490322, arrivals 85/226. -/
theorem cell4_arrivals :
    iter 85 71490322 = 1 ∧ iter 226 643412897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71490322 ↔ P 643412897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71490322 ≠ iter k 643412897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3878: u = 3 + 3878*64 = 248195, B = 142960402, arrivals 189/189. -/
theorem cell5_arrivals :
    iter 189 142960402 = 1 ∧ iter 189 1286643617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142960402 ↔ P 1286643617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 12075905. -/
theorem cell5_meet : iter 21 142960402 = iter 21 1286643617 := by
  decide +kernel
/-- Cell 6 at j = 3878: u = 99 + 3878*128 = 496483, B = 285974290, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 285974290 = 1 ∧ iter 133 2573768609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285974290 ↔ P 2573768609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 71, value 490826. -/
theorem cell6_meet : iter 71 285974290 = iter 71 2573768609 := by
  decide +kernel
/-- Cell 7 at j = 3878: u = 35 + 3878*256 = 992803, B = 571854610, arrivals 88/99. -/
theorem cell7_arrivals :
    iter 88 571854610 = 1 ∧ iter 99 5146691489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571854610 ↔ P 5146691489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 571854610 ≠ iter k 5146691489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3878: u = 419 + 3878*512 = 1985955, B = 1143910162, arrivals 146/211. -/
theorem cell8_arrivals :
    iter 146 1143910162 = 1 ∧ iter 211 10295191457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143910162 ↔ P 10295191457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1143910162 ≠ iter k 10295191457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3878: u = 675 + 3878*1024 = 3971747, B = 2287726354, arrivals 174/136. -/
theorem cell9_arrivals :
    iter 174 2287726354 = 1 ∧ iter 136 20589537185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2287726354 ↔ P 20589537185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2287726354 = iter 173 20589537185 := by
  decide +kernel
/-- Cell 10 at j = 3878: u = 163 + 3878*2048 = 7942307, B = 4574768914, arrivals 118/137. -/
theorem cell10_arrivals :
    iter 118 4574768914 = 1 ∧ iter 137 41172920225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4574768914 ↔ P 41172920225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4574768914 ≠ iter k 41172920225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3878: u = 1187 + 3878*4096 = 15885475, B = 9150033682, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 9150033682 = 1 ∧ iter 168 82350303137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9150033682 ↔ P 82350303137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 103170476. -/
theorem cell11_meet : iter 35 9150033682 = iter 35 82350303137 := by
  decide +kernel
/-- Cell 12 at j = 3878: u = 7331 + 3878*8192 = 31775907, B = 18302922514, arrivals 150/142. -/
theorem cell12_arrivals :
    iter 150 18302922514 = 1 ∧ iter 142 164726302625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18302922514 ↔ P 164726302625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 18302922514 = iter 149 164726302625 := by
  decide +kernel
/-- Cell 13 at j = 3878: u = 3235 + 3878*16384 = 63540387, B = 36599262994, arrivals 216/205. -/
theorem cell13_arrivals :
    iter 216 36599262994 = 1 ∧ iter 205 329393366945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36599262994 ↔ P 329393366945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36599262994 ≠ iter k 329393366945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3878: u = 11427 + 3878*32768 = 127085731, B = 73201381138, arrivals 125/217. -/
theorem cell14_arrivals :
    iter 125 73201381138 = 1 ∧ iter 217 658812430241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73201381138 ↔ P 658812430241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 73201381138 = iter 216 658812430241 := by
  decide +kernel
/-- Cell 16 at j = 3878: u = 27811 + 3878*131072 = 508325027, B = 292795215634, arrivals 238/127. -/
theorem cell16_arrivals :
    iter 238 292795215634 = 1 ∧ iter 127 2635156940705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292795215634 ↔ P 2635156940705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 292795215634 ≠ iter k 2635156940705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3878: u = 224419 + 3878*262144 = 1016818851, B = 585687658258, arrivals 128/266. -/
theorem cell17_arrivals :
    iter 128 585687658258 = 1 ∧ iter 266 5271188924321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585687658258 ↔ P 5271188924321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 585687658258 = iter 265 5271188924321 := by
  decide +kernel
/-- Cell 18 at j = 3878: u = 93347 + 3878*524288 = 2033282211, B = 1171170553618, arrivals 286/286. -/
theorem cell18_arrivals :
    iter 286 1171170553618 = 1 ∧ iter 286 10540534982561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171170553618 ↔ P 10540534982561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 68778335. -/
theorem cell18_meet : iter 41 1171170553618 = iter 41 10540534982561 := by
  decide +kernel
/-- Cell 28 at j = 3878: u = 409824419 + 3878*452984832 = 1757085002915, B = 1012080961679122, arrivals 283/272. -/
theorem cell28_arrivals :
    iter 283 1012080961679122 = 1 ∧ iter 272 9108728655112097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012080961679122 ↔ P 9108728655112097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1012080961679122 ≠ iter k 9108728655112097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3878: [1, 2, 3, 4, 7, 8, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8935570 ≠ iter k 80420129 ∧
    iter k 17873938 ≠ iter k 160865441 ∧
    iter k 35746066 ≠ iter k 321714593 ∧
    iter k 71490322 ≠ iter k 643412897 ∧
    iter k 571854610 ≠ iter k 5146691489 ∧
    iter k 1143910162 ≠ iter k 10295191457 ∧
    iter k 4574768914 ≠ iter k 41172920225 ∧
    iter k 36599262994 ≠ iter k 329393366945 ∧
    iter k 292795215634 ≠ iter k 2635156940705 ∧
    iter k 1012080961679122 ≠ iter k 9108728655112097 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3878
