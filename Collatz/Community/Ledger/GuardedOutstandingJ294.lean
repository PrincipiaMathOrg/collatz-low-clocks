set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 294.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 294, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 294 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 294.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ294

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










/-- Cell 0 at j = 294: u = 0 + 294*2 = 588, B = 338770, arrivals 58/58. -/
theorem cell0_arrivals :
    iter 58 338770 = 1 ∧ iter 58 3048929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338770 ↔ P 3048929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 128. -/
theorem cell0_meet : iter 51 338770 = iter 51 3048929 := by
  decide +kernel
/-- Cell 1 at j = 294: u = 1 + 294*4 = 1177, B = 678034, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 678034 = 1 ∧ iter 75 6102305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678034 ↔ P 6102305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 2549. -/
theorem cell1_meet : iter 35 678034 = iter 35 6102305 := by
  decide +kernel
/-- Cell 2 at j = 294: u = 7 + 294*8 = 2359, B = 1358866, arrivals 76/95. -/
theorem cell2_arrivals :
    iter 76 1358866 = 1 ∧ iter 95 12229793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1358866 ↔ P 12229793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1358866 ≠ iter k 12229793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 294: u = 11 + 294*16 = 4715, B = 2715922, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 2715922 = 1 ∧ iter 142 24443297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2715922 ↔ P 24443297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 24527. -/
theorem cell3_meet : iter 48 2715922 = iter 48 24443297 := by
  decide +kernel
/-- Cell 4 at j = 294: u = 19 + 294*32 = 9427, B = 5430034, arrivals 151/94. -/
theorem cell4_arrivals :
    iter 151 5430034 = 1 ∧ iter 94 48870305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5430034 ↔ P 48870305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5430034 ≠ iter k 48870305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 294: u = 3 + 294*64 = 18819, B = 10839826, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 10839826 = 1 ∧ iter 125 97558433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10839826 ↔ P 97558433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 915644. -/
theorem cell5_meet : iter 21 10839826 = iter 21 97558433 := by
  decide +kernel
/-- Cell 6 at j = 294: u = 99 + 294*128 = 37731, B = 21733138, arrivals 96/99. -/
theorem cell6_arrivals :
    iter 96 21733138 = 1 ∧ iter 99 195598241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21733138 ↔ P 195598241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21733138 ≠ iter k 195598241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 294: u = 35 + 294*256 = 75299, B = 43372306, arrivals 135/97. -/
theorem cell7_arrivals :
    iter 135 43372306 = 1 ∧ iter 97 390350753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43372306 ↔ P 390350753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 43372306 = iter 134 390350753 := by
  decide +kernel
/-- Cell 8 at j = 294: u = 419 + 294*512 = 150947, B = 86945554, arrivals 90/155. -/
theorem cell8_arrivals :
    iter 90 86945554 = 1 ∧ iter 155 782509985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86945554 ↔ P 782509985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 86945554 ≠ iter k 782509985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 294: u = 675 + 294*1024 = 301731, B = 173797138, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 173797138 = 1 ∧ iter 156 1564174241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173797138 ↔ P 1564174241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 389. -/
theorem cell9_meet : iter 79 173797138 = iter 79 1564174241 := by
  decide +kernel
/-- Cell 10 at j = 294: u = 163 + 294*2048 = 602275, B = 346910482, arrivals 68/68. -/
theorem cell10_arrivals :
    iter 68 346910482 = 1 ∧ iter 68 3122194337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346910482 ↔ P 3122194337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 128. -/
theorem cell10_meet : iter 61 346910482 = iter 61 3122194337 := by
  decide +kernel
/-- Cell 11 at j = 294: u = 1187 + 294*4096 = 1205411, B = 694316818, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 694316818 = 1 ∧ iter 101 6248851361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694316818 ↔ P 6248851361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 3479429. -/
theorem cell11_meet : iter 33 694316818 = iter 33 6248851361 := by
  decide +kernel
/-- Cell 12 at j = 294: u = 7331 + 294*8192 = 2415779, B = 1391488786, arrivals 105/102. -/
theorem cell12_arrivals :
    iter 105 1391488786 = 1 ∧ iter 102 12523399073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1391488786 ↔ P 12523399073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1391488786 ≠ iter k 12523399073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 294: u = 3235 + 294*16384 = 4820131, B = 2776395538, arrivals 95/301. -/
theorem cell13_arrivals :
    iter 95 2776395538 = 1 ∧ iter 301 24987559841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2776395538 ↔ P 24987559841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 300, value 2. -/
theorem cell13_meet : iter 300 2776395538 = iter 300 24987559841 := by
  decide +kernel
/-- Cell 14 at j = 294: u = 11427 + 294*32768 = 9645219, B = 5555646226, arrivals 245/264. -/
theorem cell14_arrivals :
    iter 245 5555646226 = 1 ∧ iter 264 50000816033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5555646226 ↔ P 50000816033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5555646226 ≠ iter k 50000816033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 294: u = 27811 + 294*131072 = 38562979, B = 22212275986, arrivals 98/174. -/
theorem cell16_arrivals :
    iter 98 22212275986 = 1 ∧ iter 174 199910483873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22212275986 ↔ P 199910483873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 22212275986 = iter 173 199910483873 := by
  decide +kernel
/-- Cell 17 at j = 294: u = 224419 + 294*262144 = 77294755, B = 44521778962, arrivals 107/145. -/
theorem cell17_arrivals :
    iter 107 44521778962 = 1 ∧ iter 145 400696010657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44521778962 ↔ P 400696010657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 44521778962 = iter 144 400696010657 := by
  decide +kernel
/-- Cell 18 at j = 294: u = 93347 + 294*524288 = 154234019, B = 88838795026, arrivals 100/184. -/
theorem cell18_arrivals :
    iter 100 88838795026 = 1 ∧ iter 184 799549155233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88838795026 ↔ P 799549155233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 88838795026 = iter 183 799549155233 := by
  decide +kernel
/-- Cell 28 at j = 294: u = 409824419 + 294*452984832 = 133587365027, B = 76946322255634, arrivals 376/319. -/
theorem cell28_arrivals :
    iter 376 76946322255634 = 1 ∧ iter 319 692516900300705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76946322255634 ↔ P 692516900300705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 76946322255634 ≠ iter k 692516900300705 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 294: [2, 4, 6, 8, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1358866 ≠ iter k 12229793 ∧
    iter k 5430034 ≠ iter k 48870305 ∧
    iter k 21733138 ≠ iter k 195598241 ∧
    iter k 86945554 ≠ iter k 782509985 ∧
    iter k 1391488786 ≠ iter k 12523399073 ∧
    iter k 5555646226 ≠ iter k 50000816033 ∧
    iter k 76946322255634 ≠ iter k 692516900300705 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ294
