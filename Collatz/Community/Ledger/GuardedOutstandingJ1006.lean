set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1006.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1006, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1006 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1006.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1006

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










/-- Cell 0 at j = 1006: u = 0 + 1006*2 = 2012, B = 1158994, arrivals 163/106. -/
theorem cell0_arrivals :
    iter 163 1158994 = 1 ∧ iter 106 10430945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158994 ↔ P 10430945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1158994 ≠ iter k 10430945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1006: u = 1 + 1006*4 = 4025, B = 2318482, arrivals 69/69. -/
theorem cell1_arrivals :
    iter 69 2318482 = 1 ∧ iter 69 20866337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2318482 ↔ P 20866337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 1937. -/
theorem cell1_meet : iter 34 2318482 = iter 34 20866337 := by
  decide +kernel
/-- Cell 2 at j = 1006: u = 7 + 1006*8 = 8055, B = 4639762, arrivals 70/108. -/
theorem cell2_arrivals :
    iter 70 4639762 = 1 ∧ iter 108 41757857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4639762 ↔ P 41757857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4639762 = iter 107 41757857 := by
  decide +kernel
/-- Cell 3 at j = 1006: u = 11 + 1006*16 = 16107, B = 9277714, arrivals 166/109. -/
theorem cell3_arrivals :
    iter 166 9277714 = 1 ∧ iter 109 83499425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9277714 ↔ P 83499425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9277714 ≠ iter k 83499425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1006: u = 19 + 1006*32 = 32211, B = 18553618, arrivals 64/110. -/
theorem cell4_arrivals :
    iter 64 18553618 = 1 ∧ iter 110 166982561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18553618 ↔ P 166982561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 18553618 = iter 109 166982561 := by
  decide +kernel
/-- Cell 5 at j = 1006: u = 3 + 1006*64 = 64387, B = 37086994, arrivals 138/95. -/
theorem cell5_arrivals :
    iter 138 37086994 = 1 ∧ iter 95 333782945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37086994 ↔ P 333782945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37086994 ≠ iter k 333782945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1006: u = 99 + 1006*128 = 128867, B = 74227474, arrivals 74/112. -/
theorem cell6_arrivals :
    iter 74 74227474 = 1 ∧ iter 112 668047265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74227474 ↔ P 668047265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 2. -/
theorem cell6_meet : iter 111 74227474 = iter 111 668047265 := by
  decide +kernel
/-- Cell 7 at j = 1006: u = 35 + 1006*256 = 257571, B = 148360978, arrivals 140/97. -/
theorem cell7_arrivals :
    iter 140 148360978 = 1 ∧ iter 97 1335248801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148360978 ↔ P 1335248801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 148360978 ≠ iter k 1335248801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1006: u = 419 + 1006*512 = 515491, B = 296922898, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 296922898 = 1 ∧ iter 144 2672306081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296922898 ↔ P 2672306081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 33441545. -/
theorem cell8_meet : iter 19 296922898 = iter 19 2672306081 := by
  decide +kernel
/-- Cell 9 at j = 1006: u = 675 + 1006*1024 = 1030819, B = 593751826, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 593751826 = 1 ∧ iter 145 5343766433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593751826 ↔ P 5343766433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 7052960. -/
theorem cell9_meet : iter 27 593751826 = iter 27 5343766433 := by
  decide +kernel
/-- Cell 10 at j = 1006: u = 163 + 1006*2048 = 2060451, B = 1186819858, arrivals 116/143. -/
theorem cell10_arrivals :
    iter 116 1186819858 = 1 ∧ iter 143 10681378721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186819858 ↔ P 10681378721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1186819858 ≠ iter k 10681378721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1006: u = 1187 + 1006*4096 = 4121763, B = 2374135570, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 2374135570 = 1 ∧ iter 101 21367220129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2374135570 ↔ P 21367220129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 7528889. -/
theorem cell11_meet : iter 40 2374135570 = iter 40 21367220129 := by
  decide +kernel
/-- Cell 12 at j = 1006: u = 7331 + 1006*8192 = 8248483, B = 4751126290, arrivals 118/132. -/
theorem cell12_arrivals :
    iter 118 4751126290 = 1 ∧ iter 132 42760136609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4751126290 ↔ P 42760136609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2. -/
theorem cell12_meet : iter 131 4751126290 = iter 131 42760136609 := by
  decide +kernel
/-- Cell 13 at j = 1006: u = 3235 + 1006*16384 = 16485539, B = 9495670546, arrivals 100/100. -/
theorem cell13_arrivals :
    iter 100 9495670546 = 1 ∧ iter 100 85461034913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9495670546 ↔ P 85461034913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 2117306. -/
theorem cell13_meet : iter 47 9495670546 = iter 47 85461034913 := by
  decide +kernel
/-- Cell 14 at j = 1006: u = 11427 + 1006*32768 = 32976035, B = 18994196242, arrivals 131/166. -/
theorem cell14_arrivals :
    iter 131 18994196242 = 1 ∧ iter 166 170947766177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18994196242 ↔ P 170947766177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18994196242 ≠ iter k 170947766177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1006: u = 27811 + 1006*131072 = 131886243, B = 75966476050, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 75966476050 = 1 ∧ iter 179 683698284449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75966476050 ↔ P 683698284449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 180679349. -/
theorem cell16_meet : iter 42 75966476050 = iter 42 683698284449 := by
  decide +kernel
/-- Cell 17 at j = 1006: u = 224419 + 1006*262144 = 263941283, B = 152030179090, arrivals 123/245. -/
theorem cell17_arrivals :
    iter 123 152030179090 = 1 ∧ iter 245 1368271611809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152030179090 ↔ P 1368271611809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 152030179090 = iter 244 1368271611809 := by
  decide +kernel
/-- Cell 18 at j = 1006: u = 93347 + 1006*524288 = 527527075, B = 303855595282, arrivals 181/170. -/
theorem cell18_arrivals :
    iter 181 303855595282 = 1 ∧ iter 170 2734700357537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303855595282 ↔ P 2734700357537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 303855595282 ≠ iter k 2734700357537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1006: u = 409824419 + 1006*452984832 = 456112565411, B = 262720837676818, arrivals 232/362. -/
theorem cell28_arrivals :
    iter 232 262720837676818 = 1 ∧ iter 362 2364487539091361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262720837676818 ↔ P 2364487539091361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 361, value 2. -/
theorem cell28_meet : iter 361 262720837676818 = iter 361 2364487539091361 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1006: [0, 3, 5, 7, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1158994 ≠ iter k 10430945 ∧
    iter k 9277714 ≠ iter k 83499425 ∧
    iter k 37086994 ≠ iter k 333782945 ∧
    iter k 148360978 ≠ iter k 1335248801 ∧
    iter k 1186819858 ≠ iter k 10681378721 ∧
    iter k 18994196242 ≠ iter k 170947766177 ∧
    iter k 303855595282 ≠ iter k 2734700357537 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1006
