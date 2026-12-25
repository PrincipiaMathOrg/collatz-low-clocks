set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1189.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1189, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1189 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1189.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1189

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










/-- Cell 0 at j = 1189: u = 0 + 1189*2 = 2378, B = 1369810, arrivals 76/130. -/
theorem cell0_arrivals :
    iter 76 1369810 = 1 ∧ iter 130 12328289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1369810 ↔ P 12328289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1369810 = iter 129 12328289 := by
  decide +kernel
/-- Cell 1 at j = 1189: u = 1 + 1189*4 = 4757, B = 2740114, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 2740114 = 1 ∧ iter 131 24661025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2740114 ↔ P 24661025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 5150. -/
theorem cell1_meet : iter 36 2740114 = iter 36 24661025 := by
  decide +kernel
/-- Cell 2 at j = 1189: u = 7 + 1189*8 = 9519, B = 5483026, arrivals 151/127. -/
theorem cell2_arrivals :
    iter 151 5483026 = 1 ∧ iter 127 49347233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5483026 ↔ P 49347233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 5483026 = iter 150 49347233 := by
  decide +kernel
/-- Cell 3 at j = 1189: u = 11 + 1189*16 = 19035, B = 10964242, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 10964242 = 1 ∧ iter 98 98678177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10964242 ↔ P 98678177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 586082. -/
theorem cell3_meet : iter 28 10964242 = iter 28 98678177 := by
  decide +kernel
/-- Cell 4 at j = 1189: u = 19 + 1189*32 = 38067, B = 21926674, arrivals 172/126. -/
theorem cell4_arrivals :
    iter 172 21926674 = 1 ∧ iter 126 197340065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21926674 ↔ P 197340065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 21926674 = iter 171 197340065 := by
  decide +kernel
/-- Cell 5 at j = 1189: u = 3 + 1189*64 = 76099, B = 43833106, arrivals 135/62. -/
theorem cell5_arrivals :
    iter 135 43833106 = 1 ∧ iter 62 394497953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43833106 ↔ P 394497953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 43833106 ≠ iter k 394497953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1189: u = 99 + 1189*128 = 152291, B = 87719698, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 87719698 = 1 ∧ iter 174 789477281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87719698 ↔ P 789477281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 11114561. -/
theorem cell6_meet : iter 22 87719698 = iter 22 789477281 := by
  decide +kernel
/-- Cell 7 at j = 1189: u = 35 + 1189*256 = 304419, B = 175345426, arrivals 164/99. -/
theorem cell7_arrivals :
    iter 164 175345426 = 1 ∧ iter 99 1578108833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175345426 ↔ P 1578108833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 175345426 ≠ iter k 1578108833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1189: u = 419 + 1189*512 = 609187, B = 350891794, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 350891794 = 1 ∧ iter 119 3158026145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350891794 ↔ P 3158026145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 25008689. -/
theorem cell8_meet : iter 26 350891794 = iter 26 3158026145 := by
  decide +kernel
/-- Cell 9 at j = 1189: u = 675 + 1189*1024 = 1218211, B = 701689618, arrivals 120/104. -/
theorem cell9_arrivals :
    iter 120 701689618 = 1 ∧ iter 104 6315206561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701689618 ↔ P 6315206561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 701689618 = iter 119 6315206561 := by
  decide +kernel
/-- Cell 10 at j = 1189: u = 163 + 1189*2048 = 2435235, B = 1402695442, arrivals 151/151. -/
theorem cell10_arrivals :
    iter 151 1402695442 = 1 ∧ iter 151 12624258977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1402695442 ↔ P 12624258977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 61, value 1127234. -/
theorem cell10_meet : iter 61 1402695442 = iter 61 12624258977 := by
  decide +kernel
/-- Cell 11 at j = 1189: u = 1187 + 1189*4096 = 4871331, B = 2805886738, arrivals 168/136. -/
theorem cell11_arrivals :
    iter 168 2805886738 = 1 ∧ iter 136 25252980641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2805886738 ↔ P 25252980641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 2805886738 = iter 167 25252980641 := by
  decide +kernel
/-- Cell 12 at j = 1189: u = 7331 + 1189*8192 = 9747619, B = 5614628626, arrivals 161/180. -/
theorem cell12_arrivals :
    iter 161 5614628626 = 1 ∧ iter 180 50531657633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5614628626 ↔ P 50531657633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5614628626 ≠ iter k 50531657633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1189: u = 3235 + 1189*16384 = 19483811, B = 11222675218, arrivals 138/89. -/
theorem cell13_arrivals :
    iter 138 11222675218 = 1 ∧ iter 89 101004076961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11222675218 ↔ P 101004076961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11222675218 ≠ iter k 101004076961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1189: u = 11427 + 1189*32768 = 38972579, B = 22448205586, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 22448205586 = 1 ∧ iter 155 202033850273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22448205586 ↔ P 202033850273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 7535. -/
theorem cell14_meet : iter 96 22448205586 = iter 96 202033850273 := by
  decide +kernel
/-- Cell 16 at j = 1189: u = 27811 + 1189*131072 = 155872419, B = 89782513426, arrivals 92/141. -/
theorem cell16_arrivals :
    iter 92 89782513426 = 1 ∧ iter 141 808042620833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89782513426 ↔ P 808042620833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 89782513426 ≠ iter k 808042620833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1189: u = 224419 + 1189*262144 = 311913635, B = 179662253842, arrivals 112/185. -/
theorem cell17_arrivals :
    iter 112 179662253842 = 1 ∧ iter 185 1616960284577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179662253842 ↔ P 1616960284577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 179662253842 ≠ iter k 1616960284577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1189: u = 93347 + 1189*524288 = 623471779, B = 359119744786, arrivals 129/259. -/
theorem cell18_arrivals :
    iter 129 359119744786 = 1 ∧ iter 259 3232077703073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359119744786 ↔ P 3232077703073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 359119744786 = iter 258 3232077703073 := by
  decide +kernel
/-- Cell 28 at j = 1189: u = 409824419 + 1189*452984832 = 539008789667, B = 310469062848274, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 310469062848274 = 1 ∧ iter 237 2794221565634465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310469062848274 ↔ P 2794221565634465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 16483628. -/
theorem cell28_meet : iter 105 310469062848274 = iter 105 2794221565634465 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1189: [5, 7, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 43833106 ≠ iter k 394497953 ∧
    iter k 175345426 ≠ iter k 1578108833 ∧
    iter k 5614628626 ≠ iter k 50531657633 ∧
    iter k 11222675218 ≠ iter k 101004076961 ∧
    iter k 89782513426 ≠ iter k 808042620833 ∧
    iter k 179662253842 ≠ iter k 1616960284577 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1189
