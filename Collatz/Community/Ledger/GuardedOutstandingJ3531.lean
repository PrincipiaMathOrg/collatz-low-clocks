set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3531.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3531, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3531 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3531.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3531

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










/-- Cell 0 at j = 3531: u = 0 + 3531*2 = 7062, B = 4067794, arrivals 76/187. -/
theorem cell0_arrivals :
    iter 76 4067794 = 1 ∧ iter 187 36610145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4067794 ↔ P 36610145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4067794 ≠ iter k 36610145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3531: u = 1 + 3531*4 = 14125, B = 8136082, arrivals 93/142. -/
theorem cell1_arrivals :
    iter 93 8136082 = 1 ∧ iter 142 73224737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8136082 ↔ P 73224737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8136082 ≠ iter k 73224737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3531: u = 7 + 3531*8 = 28255, B = 16274962, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16274962 = 1 ∧ iter 94 146474657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16274962 ↔ P 146474657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 55, value 93008. -/
theorem cell2_meet : iter 55 16274962 = iter 55 146474657 := by
  decide +kernel
/-- Cell 3 at j = 3531: u = 11 + 3531*16 = 56507, B = 32548114, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 32548114 = 1 ∧ iter 95 292933025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32548114 ↔ P 292933025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 206435. -/
theorem cell3_meet : iter 39 32548114 = iter 39 292933025 := by
  decide +kernel
/-- Cell 4 at j = 3531: u = 19 + 3531*32 = 113011, B = 65094418, arrivals 88/164. -/
theorem cell4_arrivals :
    iter 88 65094418 = 1 ∧ iter 164 585849761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65094418 ↔ P 585849761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 65094418 = iter 163 585849761 := by
  decide +kernel
/-- Cell 5 at j = 3531: u = 3 + 3531*64 = 225987, B = 130168594, arrivals 173/97. -/
theorem cell5_arrivals :
    iter 173 130168594 = 1 ∧ iter 97 1171517345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130168594 ↔ P 1171517345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 130168594 = iter 172 1171517345 := by
  decide +kernel
/-- Cell 6 at j = 3531: u = 99 + 3531*128 = 452067, B = 260390674, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 260390674 = 1 ∧ iter 174 2343516065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260390674 ↔ P 2343516065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 55675532. -/
theorem cell6_meet : iter 26 260390674 = iter 26 2343516065 := by
  decide +kernel
/-- Cell 7 at j = 3531: u = 35 + 3531*256 = 903971, B = 520687378, arrivals 240/148. -/
theorem cell7_arrivals :
    iter 240 520687378 = 1 ∧ iter 148 4686186401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520687378 ↔ P 4686186401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 239, value 2. -/
theorem cell7_meet : iter 239 520687378 = iter 239 4686186401 := by
  decide +kernel
/-- Cell 8 at j = 3531: u = 419 + 3531*512 = 1808291, B = 1041575698, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1041575698 = 1 ∧ iter 176 9374181281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041575698 ↔ P 9374181281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 146969. -/
theorem cell8_meet : iter 54 1041575698 = iter 54 9374181281 := by
  decide +kernel
/-- Cell 9 at j = 3531: u = 675 + 3531*1024 = 3616419, B = 2083057426, arrivals 177/101. -/
theorem cell9_arrivals :
    iter 177 2083057426 = 1 ∧ iter 101 18747516833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2083057426 ↔ P 18747516833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2083057426 = iter 176 18747516833 := by
  decide +kernel
/-- Cell 10 at j = 3531: u = 163 + 3531*2048 = 7231651, B = 4165431058, arrivals 86/140. -/
theorem cell10_arrivals :
    iter 86 4165431058 = 1 ∧ iter 140 37488879521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4165431058 ↔ P 37488879521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4165431058 = iter 139 37488879521 := by
  decide +kernel
/-- Cell 11 at j = 3531: u = 1187 + 3531*4096 = 14464163, B = 8331357970, arrivals 103/141. -/
theorem cell11_arrivals :
    iter 103 8331357970 = 1 ∧ iter 141 74982221729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8331357970 ↔ P 74982221729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8331357970 = iter 140 74982221729 := by
  decide +kernel
/-- Cell 12 at j = 3531: u = 7331 + 3531*8192 = 28933283, B = 16665571090, arrivals 104/142. -/
theorem cell12_arrivals :
    iter 104 16665571090 = 1 ∧ iter 142 149990139809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16665571090 ↔ P 149990139809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 16665571090 = iter 141 149990139809 := by
  decide +kernel
/-- Cell 13 at j = 3531: u = 3235 + 3531*16384 = 57855139, B = 33324560146, arrivals 181/200. -/
theorem cell13_arrivals :
    iter 181 33324560146 = 1 ∧ iter 200 299921041313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33324560146 ↔ P 299921041313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33324560146 ≠ iter k 299921041313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3531: u = 11427 + 3531*32768 = 115715235, B = 66651975442, arrivals 182/174. -/
theorem cell14_arrivals :
    iter 182 66651975442 = 1 ∧ iter 174 599867778977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66651975442 ↔ P 599867778977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 66651975442 = iter 181 599867778977 := by
  decide +kernel
/-- Cell 16 at j = 3531: u = 27811 + 3531*131072 = 462843043, B = 266597592850, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 266597592850 = 1 ∧ iter 203 2399378335649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266597592850 ↔ P 2399378335649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 182. -/
theorem cell16_meet : iter 143 266597592850 = iter 143 2399378335649 := by
  decide +kernel
/-- Cell 17 at j = 3531: u = 224419 + 3531*262144 = 925854883, B = 533292412690, arrivals 177/147. -/
theorem cell17_arrivals :
    iter 177 533292412690 = 1 ∧ iter 147 4799631714209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533292412690 ↔ P 4799631714209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 533292412690 = iter 176 4799631714209 := by
  decide +kernel
/-- Cell 18 at j = 3531: u = 93347 + 3531*524288 = 1851354275, B = 1066380062482, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 1066380062482 = 1 ∧ iter 205 9597420562337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066380062482 ↔ P 9597420562337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 51014. -/
theorem cell18_meet : iter 121 1066380062482 = iter 121 9597420562337 := by
  decide +kernel
/-- Cell 28 at j = 3531: u = 409824419 + 3531*452984832 = 1599899266211, B = 921541977337618, arrivals 167/191. -/
theorem cell28_arrivals :
    iter 167 921541977337618 = 1 ∧ iter 191 8293877796038561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921541977337618 ↔ P 8293877796038561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 921541977337618 = iter 190 8293877796038561 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3531: [0, 1, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4067794 ≠ iter k 36610145 ∧
    iter k 8136082 ≠ iter k 73224737 ∧
    iter k 33324560146 ≠ iter k 299921041313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3531
