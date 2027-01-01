set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3628.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3628, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3628 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3628.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3628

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










/-- Cell 0 at j = 3628: u = 0 + 3628*2 = 7256, B = 4179538, arrivals 122/233. -/
theorem cell0_arrivals :
    iter 122 4179538 = 1 ∧ iter 233 37615841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4179538 ↔ P 37615841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4179538 ≠ iter k 37615841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3628: u = 1 + 3628*4 = 14513, B = 8359570, arrivals 93/93. -/
theorem cell1_arrivals :
    iter 93 8359570 = 1 ∧ iter 93 75236129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8359570 ↔ P 75236129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 38. -/
theorem cell1_meet : iter 78 8359570 = iter 78 75236129 := by
  decide +kernel
/-- Cell 2 at j = 3628: u = 7 + 3628*8 = 29031, B = 16721938, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16721938 = 1 ∧ iter 94 150497441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16721938 ↔ P 150497441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 38. -/
theorem cell2_meet : iter 79 16721938 = iter 79 150497441 := by
  decide +kernel
/-- Cell 3 at j = 3628: u = 11 + 3628*16 = 58059, B = 33442066, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 33442066 = 1 ∧ iter 133 300978593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33442066 ↔ P 300978593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 212105. -/
theorem cell3_meet : iter 39 33442066 = iter 39 300978593 := by
  decide +kernel
/-- Cell 4 at j = 3628: u = 19 + 3628*32 = 116115, B = 66882322, arrivals 96/207. -/
theorem cell4_arrivals :
    iter 96 66882322 = 1 ∧ iter 207 601940897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66882322 ↔ P 601940897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66882322 ≠ iter k 601940897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3628: u = 3 + 3628*64 = 232195, B = 133744402, arrivals 97/127. -/
theorem cell5_arrivals :
    iter 97 133744402 = 1 ∧ iter 127 1203699617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133744402 ↔ P 1203699617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 133744402 = iter 126 1203699617 := by
  decide +kernel
/-- Cell 6 at j = 3628: u = 99 + 3628*128 = 464483, B = 267542290, arrivals 220/220. -/
theorem cell6_arrivals :
    iter 220 267542290 = 1 ∧ iter 220 2407880609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267542290 ↔ P 2407880609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 22599371. -/
theorem cell6_meet : iter 21 267542290 = iter 21 2407880609 := by
  decide +kernel
/-- Cell 7 at j = 3628: u = 35 + 3628*256 = 928803, B = 534990610, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 534990610 = 1 ∧ iter 183 4814915489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534990610 ↔ P 4814915489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53559470. -/
theorem cell7_meet : iter 16 534990610 = iter 16 4814915489 := by
  decide +kernel
/-- Cell 8 at j = 3628: u = 419 + 3628*512 = 1857955, B = 1070182162, arrivals 149/114. -/
theorem cell8_arrivals :
    iter 149 1070182162 = 1 ∧ iter 114 9631639457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070182162 ↔ P 9631639457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1070182162 ≠ iter k 9631639457 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3628: u = 675 + 3628*1024 = 3715747, B = 2140270354, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2140270354 = 1 ∧ iter 185 19262433185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2140270354 ↔ P 19262433185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 77, value 516572. -/
theorem cell9_meet : iter 77 2140270354 = iter 77 19262433185 := by
  decide +kernel
/-- Cell 10 at j = 3628: u = 163 + 3628*2048 = 7430307, B = 4279856914, arrivals 132/148. -/
theorem cell10_arrivals :
    iter 132 4279856914 = 1 ∧ iter 148 38518712225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4279856914 ↔ P 38518712225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4279856914 = iter 147 38518712225 := by
  decide +kernel
/-- Cell 11 at j = 3628: u = 1187 + 3628*4096 = 14861475, B = 8560209682, arrivals 225/225. -/
theorem cell11_arrivals :
    iter 225 8560209682 = 1 ∧ iter 225 77041887137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8560209682 ↔ P 77041887137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 434339840. -/
theorem cell11_meet : iter 36 8560209682 = iter 36 77041887137 := by
  decide +kernel
/-- Cell 12 at j = 3628: u = 7331 + 3628*8192 = 29727907, B = 17123274514, arrivals 118/142. -/
theorem cell12_arrivals :
    iter 118 17123274514 = 1 ∧ iter 142 154109470625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17123274514 ↔ P 154109470625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 17123274514 = iter 141 154109470625 := by
  decide +kernel
/-- Cell 13 at j = 3628: u = 3235 + 3628*16384 = 59444387, B = 34239966994, arrivals 189/254. -/
theorem cell13_arrivals :
    iter 189 34239966994 = 1 ∧ iter 254 308159702945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34239966994 ↔ P 308159702945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34239966994 ≠ iter k 308159702945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3628: u = 11427 + 3628*32768 = 118893731, B = 68482789138, arrivals 136/228. -/
theorem cell14_arrivals :
    iter 136 68482789138 = 1 ∧ iter 228 616345102241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68482789138 ↔ P 616345102241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 68482789138 = iter 227 616345102241 := by
  decide +kernel
/-- Cell 16 at j = 3628: u = 27811 + 3628*131072 = 475557027, B = 273920847634, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 273920847634 = 1 ∧ iter 165 2465287628705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273920847634 ↔ P 2465287628705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 51014. -/
theorem cell16_meet : iter 81 273920847634 = iter 81 2465287628705 := by
  decide +kernel
/-- Cell 17 at j = 3628: u = 224419 + 3628*262144 = 951282851, B = 547938922258, arrivals 158/193. -/
theorem cell17_arrivals :
    iter 158 547938922258 = 1 ∧ iter 193 4931450300321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547938922258 ↔ P 4931450300321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 547938922258 ≠ iter k 4931450300321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3628: u = 93347 + 3628*524288 = 1902210211, B = 1095673081618, arrivals 213/259. -/
theorem cell18_arrivals :
    iter 213 1095673081618 = 1 ∧ iter 259 9861057734561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095673081618 ↔ P 9861057734561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1095673081618 = iter 258 9861057734561 := by
  decide +kernel
/-- Cell 28 at j = 3628: u = 409824419 + 3628*452984832 = 1643838794915, B = 946851145871122, arrivals 424/348. -/
theorem cell28_arrivals :
    iter 424 946851145871122 = 1 ∧ iter 348 8521660312840097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946851145871122 ↔ P 8521660312840097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 423, value 2. -/
theorem cell28_meet : iter 423 946851145871122 = iter 423 8521660312840097 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3628: [0, 4, 8, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4179538 ≠ iter k 37615841 ∧
    iter k 66882322 ≠ iter k 601940897 ∧
    iter k 1070182162 ≠ iter k 9631639457 ∧
    iter k 34239966994 ≠ iter k 308159702945 ∧
    iter k 547938922258 ≠ iter k 4931450300321 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3628
