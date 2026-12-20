set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 290.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 290, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 290 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 290.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ290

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










/-- Cell 0 at j = 290: u = 0 + 290*2 = 580, B = 334162, arrivals 120/185. -/
theorem cell0_arrivals :
    iter 120 334162 = 1 ∧ iter 185 3007457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334162 ↔ P 3007457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 334162 ≠ iter k 3007457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 290: u = 1 + 290*4 = 1161, B = 668818, arrivals 110/102. -/
theorem cell1_arrivals :
    iter 110 668818 = 1 ∧ iter 102 6019361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668818 ↔ P 6019361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 668818 = iter 109 6019361 := by
  decide +kernel
/-- Cell 2 at j = 290: u = 7 + 290*8 = 2327, B = 1340434, arrivals 65/84. -/
theorem cell2_arrivals :
    iter 65 1340434 = 1 ∧ iter 84 12063905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1340434 ↔ P 12063905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1340434 ≠ iter k 12063905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 290: u = 11 + 290*16 = 4651, B = 2679058, arrivals 142/169. -/
theorem cell3_arrivals :
    iter 142 2679058 = 1 ∧ iter 169 24111521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2679058 ↔ P 24111521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2679058 ≠ iter k 24111521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 290: u = 19 + 290*32 = 9299, B = 5356306, arrivals 94/170. -/
theorem cell4_arrivals :
    iter 94 5356306 = 1 ∧ iter 170 48206753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5356306 ↔ P 48206753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 5356306 = iter 169 48206753 := by
  decide +kernel
/-- Cell 5 at j = 290: u = 3 + 290*64 = 18563, B = 10692370, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 10692370 = 1 ∧ iter 98 96231329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10692370 ↔ P 96231329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 903188. -/
theorem cell5_meet : iter 21 10692370 = iter 21 96231329 := by
  decide +kernel
/-- Cell 6 at j = 290: u = 99 + 290*128 = 37219, B = 21438226, arrivals 96/99. -/
theorem cell6_arrivals :
    iter 96 21438226 = 1 ∧ iter 99 192944033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21438226 ↔ P 192944033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21438226 ≠ iter k 192944033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 290: u = 35 + 290*256 = 74275, B = 42782482, arrivals 100/116. -/
theorem cell7_arrivals :
    iter 100 42782482 = 1 ∧ iter 116 385042337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42782482 ↔ P 385042337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 2. -/
theorem cell7_meet : iter 115 42782482 = iter 115 385042337 := by
  decide +kernel
/-- Cell 8 at j = 290: u = 419 + 290*512 = 148899, B = 85765906, arrivals 117/98. -/
theorem cell8_arrivals :
    iter 117 85765906 = 1 ∧ iter 98 771893153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85765906 ↔ P 771893153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 85765906 ≠ iter k 771893153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 290: u = 675 + 290*1024 = 297635, B = 171437842, arrivals 137/175. -/
theorem cell9_arrivals :
    iter 137 171437842 = 1 ∧ iter 175 1542940577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171437842 ↔ P 1542940577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 171437842 = iter 174 1542940577 := by
  decide +kernel
/-- Cell 10 at j = 290: u = 163 + 290*2048 = 594083, B = 342191890, arrivals 103/87. -/
theorem cell10_arrivals :
    iter 103 342191890 = 1 ∧ iter 87 3079727009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342191890 ↔ P 3079727009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 2. -/
theorem cell10_meet : iter 102 342191890 = iter 102 3079727009 := by
  decide +kernel
/-- Cell 11 at j = 290: u = 1187 + 290*4096 = 1189027, B = 684879634, arrivals 131/158. -/
theorem cell11_arrivals :
    iter 131 684879634 = 1 ∧ iter 158 6163916705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684879634 ↔ P 6163916705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 684879634 ≠ iter k 6163916705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 290: u = 7331 + 290*8192 = 2383011, B = 1372614418, arrivals 105/178. -/
theorem cell12_arrivals :
    iter 105 1372614418 = 1 ∧ iter 178 12353529761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1372614418 ↔ P 12353529761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1372614418 ≠ iter k 12353529761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 290: u = 3235 + 290*16384 = 4754595, B = 2738646802, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 2738646802 = 1 ∧ iter 122 24647821217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2738646802 ↔ P 24647821217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 6862088. -/
theorem cell13_meet : iter 34 2738646802 = iter 34 24647821217 := by
  decide +kernel
/-- Cell 14 at j = 290: u = 11427 + 290*32768 = 9514147, B = 5480148754, arrivals 123/115. -/
theorem cell14_arrivals :
    iter 123 5480148754 = 1 ∧ iter 115 49321338785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5480148754 ↔ P 49321338785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 5480148754 = iter 122 49321338785 := by
  decide +kernel
/-- Cell 16 at j = 290: u = 27811 + 290*131072 = 38038691, B = 21910286098, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 21910286098 = 1 ∧ iter 109 197192574881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21910286098 ↔ P 197192574881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 73199315. -/
theorem cell16_meet : iter 32 21910286098 = iter 32 197192574881 := by
  decide +kernel
/-- Cell 17 at j = 290: u = 224419 + 290*262144 = 76246179, B = 43917799186, arrivals 183/126. -/
theorem cell17_arrivals :
    iter 183 43917799186 = 1 ∧ iter 126 395260192673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43917799186 ↔ P 395260192673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 43917799186 ≠ iter k 395260192673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 290: u = 93347 + 290*524288 = 152136867, B = 87630835474, arrivals 165/268. -/
theorem cell18_arrivals :
    iter 165 87630835474 = 1 ∧ iter 268 788677519265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87630835474 ↔ P 788677519265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 87630835474 ≠ iter k 788677519265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 290: u = 409824419 + 290*452984832 = 131775425699, B = 75902645202706, arrivals 173/197. -/
theorem cell28_arrivals :
    iter 173 75902645202706 = 1 ∧ iter 197 683123806824353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75902645202706 ↔ P 683123806824353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 196, value 2. -/
theorem cell28_meet : iter 196 75902645202706 = iter 196 683123806824353 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 290: [0, 2, 3, 6, 8, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 334162 ≠ iter k 3007457 ∧
    iter k 1340434 ≠ iter k 12063905 ∧
    iter k 2679058 ≠ iter k 24111521 ∧
    iter k 21438226 ≠ iter k 192944033 ∧
    iter k 85765906 ≠ iter k 771893153 ∧
    iter k 684879634 ≠ iter k 6163916705 ∧
    iter k 1372614418 ≠ iter k 12353529761 ∧
    iter k 43917799186 ≠ iter k 395260192673 ∧
    iter k 87630835474 ≠ iter k 788677519265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ290
