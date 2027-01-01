set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3842.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3842, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3842 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3842.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3842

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










/-- Cell 0 at j = 3842: u = 0 + 3842*2 = 7684, B = 4426066, arrivals 119/81. -/
theorem cell0_arrivals :
    iter 119 4426066 = 1 ∧ iter 81 39834593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4426066 ↔ P 39834593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4426066 = iter 118 39834593 := by
  decide +kernel
/-- Cell 1 at j = 3842: u = 1 + 3842*4 = 15369, B = 8852626, arrivals 120/74. -/
theorem cell1_arrivals :
    iter 120 8852626 = 1 ∧ iter 74 79673633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8852626 ↔ P 79673633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8852626 = iter 119 79673633 := by
  decide +kernel
/-- Cell 2 at j = 3842: u = 7 + 3842*8 = 30743, B = 17708050, arrivals 83/167. -/
theorem cell2_arrivals :
    iter 83 17708050 = 1 ∧ iter 167 159372449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17708050 ↔ P 159372449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17708050 = iter 166 159372449 := by
  decide +kernel
/-- Cell 3 at j = 3842: u = 11 + 3842*16 = 61483, B = 35414290, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 35414290 = 1 ∧ iter 179 318728609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35414290 ↔ P 318728609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 3194489. -/
theorem cell3_meet : iter 32 35414290 = iter 32 318728609 := by
  decide +kernel
/-- Cell 4 at j = 3842: u = 19 + 3842*32 = 122963, B = 70826770, arrivals 77/104. -/
theorem cell4_arrivals :
    iter 77 70826770 = 1 ∧ iter 104 637440929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70826770 ↔ P 637440929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70826770 ≠ iter k 637440929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3842: u = 3 + 3842*64 = 245891, B = 141633298, arrivals 181/86. -/
theorem cell5_arrivals :
    iter 181 141633298 = 1 ∧ iter 86 1274699681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141633298 ↔ P 1274699681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141633298 ≠ iter k 1274699681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3842: u = 99 + 3842*128 = 491875, B = 283320082, arrivals 101/117. -/
theorem cell6_arrivals :
    iter 101 283320082 = 1 ∧ iter 117 2549880737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283320082 ↔ P 2549880737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 283320082 = iter 116 2549880737 := by
  decide +kernel
/-- Cell 7 at j = 3842: u = 35 + 3842*256 = 983587, B = 566546194, arrivals 126/88. -/
theorem cell7_arrivals :
    iter 126 566546194 = 1 ∧ iter 88 5098915745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566546194 ↔ P 5098915745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 566546194 = iter 125 5098915745 := by
  decide +kernel
/-- Cell 8 at j = 3842: u = 419 + 3842*512 = 1967523, B = 1133293330, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1133293330 = 1 ∧ iter 127 10199639969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133293330 ↔ P 10199639969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 9097094. -/
theorem cell8_meet : iter 45 1133293330 = iter 45 10199639969 := by
  decide +kernel
/-- Cell 9 at j = 3842: u = 675 + 3842*1024 = 3934883, B = 2266492690, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2266492690 = 1 ∧ iter 166 20398434209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2266492690 ↔ P 20398434209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 83, value 25643. -/
theorem cell9_meet : iter 83 2266492690 = iter 83 20398434209 := by
  decide +kernel
/-- Cell 10 at j = 3842: u = 163 + 3842*2048 = 7868579, B = 4532301586, arrivals 129/121. -/
theorem cell10_arrivals :
    iter 129 4532301586 = 1 ∧ iter 121 40790714273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4532301586 ↔ P 40790714273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4532301586 = iter 128 40790714273 := by
  decide +kernel
/-- Cell 11 at j = 3842: u = 1187 + 3842*4096 = 15738019, B = 9065099026, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9065099026 = 1 ∧ iter 130 81585891233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9065099026 ↔ P 81585891233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 768329. -/
theorem cell11_meet : iter 69 9065099026 = iter 69 81585891233 := by
  decide +kernel
/-- Cell 12 at j = 3842: u = 7331 + 3842*8192 = 31480995, B = 18133053202, arrivals 112/107. -/
theorem cell12_arrivals :
    iter 112 18133053202 = 1 ∧ iter 107 163197478817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18133053202 ↔ P 163197478817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18133053202 ≠ iter k 163197478817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3842: u = 3235 + 3842*16384 = 62950563, B = 36259524370, arrivals 170/132. -/
theorem cell13_arrivals :
    iter 170 36259524370 = 1 ∧ iter 132 326335719329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36259524370 ↔ P 326335719329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 36259524370 = iter 169 326335719329 := by
  decide +kernel
/-- Cell 14 at j = 3842: u = 11427 + 3842*32768 = 125906083, B = 72521903890, arrivals 198/133. -/
theorem cell14_arrivals :
    iter 198 72521903890 = 1 ∧ iter 133 652697135009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72521903890 ↔ P 652697135009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72521903890 ≠ iter k 652697135009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3842: u = 27811 + 3842*131072 = 503606435, B = 290077306642, arrivals 238/238. -/
theorem cell16_arrivals :
    iter 238 290077306642 = 1 ∧ iter 238 2610695759777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290077306642 ↔ P 2610695759777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 430715198. -/
theorem cell16_meet : iter 30 290077306642 = iter 30 2610695759777 := by
  decide +kernel
/-- Cell 17 at j = 3842: u = 224419 + 3842*262144 = 1007381667, B = 580251840274, arrivals 117/136. -/
theorem cell17_arrivals :
    iter 117 580251840274 = 1 ∧ iter 136 5222266562465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580251840274 ↔ P 5222266562465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 580251840274 ≠ iter k 5222266562465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3842: u = 93347 + 3842*524288 = 2014407843, B = 1160298917650, arrivals 137/248. -/
theorem cell18_arrivals :
    iter 137 1160298917650 = 1 ∧ iter 248 10442690258849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160298917650 ↔ P 10442690258849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1160298917650 ≠ iter k 10442690258849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3842: u = 409824419 + 3842*452984832 = 1740777548963, B = 1002687868202770, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 1002687868202770 = 1 ∧ iter 218 9024190813824929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002687868202770 ↔ P 9024190813824929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 141481161713. -/
theorem cell28_meet : iter 54 1002687868202770 = iter 54 9024190813824929 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3842: [4, 5, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70826770 ≠ iter k 637440929 ∧
    iter k 141633298 ≠ iter k 1274699681 ∧
    iter k 18133053202 ≠ iter k 163197478817 ∧
    iter k 72521903890 ≠ iter k 652697135009 ∧
    iter k 580251840274 ≠ iter k 5222266562465 ∧
    iter k 1160298917650 ≠ iter k 10442690258849 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3842
