set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1432.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1432, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1432 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1432.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1432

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










/-- Cell 0 at j = 1432: u = 0 + 1432*2 = 2864, B = 1649746, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1649746 = 1 ∧ iter 124 14847713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1649746 ↔ P 14847713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 8381. -/
theorem cell0_meet : iter 52 1649746 = iter 52 14847713 := by
  decide +kernel
/-- Cell 1 at j = 1432: u = 1 + 1432*4 = 5729, B = 3299986, arrivals 144/136. -/
theorem cell1_arrivals :
    iter 144 3299986 = 1 ∧ iter 136 29699873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3299986 ↔ P 29699873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 3299986 = iter 143 29699873 := by
  decide +kernel
/-- Cell 2 at j = 1432: u = 7 + 1432*8 = 11463, B = 6602770, arrivals 137/202. -/
theorem cell2_arrivals :
    iter 137 6602770 = 1 ∧ iter 202 59424929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6602770 ↔ P 59424929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6602770 ≠ iter k 59424929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1432: u = 11 + 1432*16 = 22923, B = 13203730, arrivals 130/127. -/
theorem cell3_arrivals :
    iter 130 13203730 = 1 ∧ iter 127 118833569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13203730 ↔ P 118833569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13203730 ≠ iter k 118833569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1432: u = 19 + 1432*32 = 45843, B = 26405650, arrivals 128/66. -/
theorem cell4_arrivals :
    iter 128 26405650 = 1 ∧ iter 66 237650849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26405650 ↔ P 237650849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 26405650 = iter 127 237650849 := by
  decide +kernel
/-- Cell 5 at j = 1432: u = 3 + 1432*64 = 91651, B = 52791058, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 52791058 = 1 ∧ iter 159 475119521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52791058 ↔ P 475119521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 7525028. -/
theorem cell5_meet : iter 25 52791058 = iter 25 475119521 := by
  decide +kernel
/-- Cell 6 at j = 1432: u = 99 + 1432*128 = 183395, B = 105635602, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 105635602 = 1 ∧ iter 103 950720417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105635602 ↔ P 950720417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 4718. -/
theorem cell6_meet : iter 62 105635602 = iter 62 950720417 := by
  decide +kernel
/-- Cell 7 at j = 1432: u = 35 + 1432*256 = 366627, B = 211177234, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 211177234 = 1 ∧ iter 104 1900595105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211177234 ↔ P 1900595105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21141569. -/
theorem cell7_meet : iter 16 211177234 = iter 16 1900595105 := by
  decide +kernel
/-- Cell 8 at j = 1432: u = 419 + 1432*512 = 733603, B = 422555410, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 422555410 = 1 ∧ iter 89 3802998689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422555410 ↔ P 3802998689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 31727441. -/
theorem cell8_meet : iter 18 422555410 = iter 18 3802998689 := by
  decide +kernel
/-- Cell 9 at j = 1432: u = 675 + 1432*1024 = 1467043, B = 845016850, arrivals 87/106. -/
theorem cell9_arrivals :
    iter 87 845016850 = 1 ∧ iter 106 7605151649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845016850 ↔ P 7605151649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 845016850 ≠ iter k 7605151649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1432: u = 163 + 1432*2048 = 2932899, B = 1689349906, arrivals 210/210. -/
theorem cell10_arrivals :
    iter 210 1689349906 = 1 ∧ iter 210 15204149153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1689349906 ↔ P 15204149153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 8729. -/
theorem cell10_meet : iter 119 1689349906 = iter 119 15204149153 := by
  decide +kernel
/-- Cell 11 at j = 1432: u = 1187 + 1432*4096 = 5866659, B = 3379195666, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3379195666 = 1 ∧ iter 146 30412760993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3379195666 ↔ P 30412760993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 10035056. -/
theorem cell11_meet : iter 29 3379195666 = iter 29 30412760993 := by
  decide +kernel
/-- Cell 12 at j = 1432: u = 7331 + 1432*8192 = 11738275, B = 6761246482, arrivals 120/193. -/
theorem cell12_arrivals :
    iter 120 6761246482 = 1 ∧ iter 193 60851218337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6761246482 ↔ P 60851218337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6761246482 ≠ iter k 60851218337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1432: u = 3235 + 1432*16384 = 23465123, B = 13515910930, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 13515910930 = 1 ∧ iter 140 121643198369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13515910930 ↔ P 121643198369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 911. -/
theorem cell13_meet : iter 111 13515910930 = iter 111 121643198369 := by
  decide +kernel
/-- Cell 14 at j = 1432: u = 11427 + 1432*32768 = 46935203, B = 27034677010, arrivals 95/157. -/
theorem cell14_arrivals :
    iter 95 27034677010 = 1 ∧ iter 157 243312093089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27034677010 ↔ P 243312093089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 27034677010 = iter 156 243312093089 := by
  decide +kernel
/-- Cell 16 at j = 1432: u = 27811 + 1432*131072 = 187722915, B = 108128399122, arrivals 197/113. -/
theorem cell16_arrivals :
    iter 197 108128399122 = 1 ∧ iter 113 973155592097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108128399122 ↔ P 973155592097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 108128399122 = iter 196 973155592097 := by
  decide +kernel
/-- Cell 17 at j = 1432: u = 224419 + 1432*262144 = 375614627, B = 216354025234, arrivals 255/255. -/
theorem cell17_arrivals :
    iter 255 216354025234 = 1 ∧ iter 255 1947186227105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216354025234 ↔ P 1947186227105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 71, value 509375. -/
theorem cell17_meet : iter 71 216354025234 = iter 71 1947186227105 := by
  decide +kernel
/-- Cell 18 at j = 1432: u = 93347 + 1432*524288 = 750873763, B = 432503287570, arrivals 145/115. -/
theorem cell18_arrivals :
    iter 145 432503287570 = 1 ∧ iter 115 3892529588129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432503287570 ↔ P 3892529588129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 432503287570 = iter 144 3892529588129 := by
  decide +kernel
/-- Cell 28 at j = 1432: u = 409824419 + 1432*452984832 = 649084103843, B = 373872443813650, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 373872443813650 = 1 ∧ iter 204 3364851994322849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373872443813650 ↔ P 3364851994322849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 533. -/
theorem cell28_meet : iter 182 373872443813650 = iter 182 3364851994322849 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1432: [2, 3, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6602770 ≠ iter k 59424929 ∧
    iter k 13203730 ≠ iter k 118833569 ∧
    iter k 845016850 ≠ iter k 7605151649 ∧
    iter k 6761246482 ≠ iter k 60851218337 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1432
