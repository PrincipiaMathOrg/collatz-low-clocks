set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1686.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1686, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1686 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1686.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1686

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










/-- Cell 0 at j = 1686: u = 0 + 1686*2 = 3372, B = 1942354, arrivals 121/94. -/
theorem cell0_arrivals :
    iter 121 1942354 = 1 ∧ iter 94 17481185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1942354 ↔ P 17481185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1942354 ≠ iter k 17481185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1686: u = 1 + 1686*4 = 6745, B = 3885202, arrivals 187/141. -/
theorem cell1_arrivals :
    iter 187 3885202 = 1 ∧ iter 141 34966817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3885202 ↔ P 34966817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 186, value 2. -/
theorem cell1_meet : iter 186 3885202 = iter 186 34966817 := by
  decide +kernel
/-- Cell 2 at j = 1686: u = 7 + 1686*8 = 13495, B = 7773202, arrivals 142/150. -/
theorem cell2_arrivals :
    iter 142 7773202 = 1 ∧ iter 150 69958817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7773202 ↔ P 69958817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 7773202 = iter 149 69958817 := by
  decide +kernel
/-- Cell 3 at j = 1686: u = 11 + 1686*16 = 26987, B = 15544594, arrivals 70/219. -/
theorem cell3_arrivals :
    iter 70 15544594 = 1 ∧ iter 219 139901345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15544594 ↔ P 139901345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15544594 ≠ iter k 139901345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1686: u = 19 + 1686*32 = 53971, B = 31087378, arrivals 136/144. -/
theorem cell4_arrivals :
    iter 136 31087378 = 1 ∧ iter 144 279786401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31087378 ↔ P 279786401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 31087378 = iter 143 279786401 := by
  decide +kernel
/-- Cell 5 at j = 1686: u = 3 + 1686*64 = 107907, B = 62154514, arrivals 107/99. -/
theorem cell5_arrivals :
    iter 107 62154514 = 1 ∧ iter 99 559390625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62154514 ↔ P 559390625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 106, value 2. -/
theorem cell5_meet : iter 106 62154514 = iter 106 559390625 := by
  decide +kernel
/-- Cell 6 at j = 1686: u = 99 + 1686*128 = 215907, B = 124362514, arrivals 108/192. -/
theorem cell6_arrivals :
    iter 108 124362514 = 1 ∧ iter 192 1119262625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124362514 ↔ P 1119262625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 124362514 = iter 191 1119262625 := by
  decide +kernel
/-- Cell 7 at j = 1686: u = 35 + 1686*256 = 431651, B = 248631058, arrivals 185/147. -/
theorem cell7_arrivals :
    iter 185 248631058 = 1 ∧ iter 147 2237679521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248631058 ↔ P 2237679521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 248631058 = iter 184 2237679521 := by
  decide +kernel
/-- Cell 8 at j = 1686: u = 419 + 1686*512 = 863651, B = 497463058, arrivals 186/110. -/
theorem cell8_arrivals :
    iter 186 497463058 = 1 ∧ iter 110 4477167521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497463058 ↔ P 4477167521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 185, value 2. -/
theorem cell8_meet : iter 185 497463058 = iter 185 4477167521 := by
  decide +kernel
/-- Cell 9 at j = 1686: u = 675 + 1686*1024 = 1727139, B = 994832146, arrivals 187/225. -/
theorem cell9_arrivals :
    iter 187 994832146 = 1 ∧ iter 225 8953489313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994832146 ↔ P 8953489313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 224, value 2. -/
theorem cell9_meet : iter 224 994832146 = iter 224 8953489313 := by
  decide +kernel
/-- Cell 10 at j = 1686: u = 163 + 1686*2048 = 3453091, B = 1988980498, arrivals 77/131. -/
theorem cell10_arrivals :
    iter 77 1988980498 = 1 ∧ iter 131 17900824481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1988980498 ↔ P 17900824481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 1988980498 = iter 130 17900824481 := by
  decide +kernel
/-- Cell 11 at j = 1686: u = 1187 + 1686*4096 = 6907043, B = 3978456850, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 3978456850 = 1 ∧ iter 159 35806111649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3978456850 ↔ P 35806111649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 23629313. -/
theorem cell11_meet : iter 28 3978456850 = iter 28 35806111649 := by
  decide +kernel
/-- Cell 12 at j = 1686: u = 7331 + 1686*8192 = 13819043, B = 7959768850, arrivals 114/160. -/
theorem cell12_arrivals :
    iter 114 7959768850 = 1 ∧ iter 160 71637919649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7959768850 ↔ P 71637919649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 7959768850 = iter 159 71637919649 := by
  decide +kernel
/-- Cell 13 at j = 1686: u = 3235 + 1686*16384 = 27626659, B = 15912955666, arrivals 172/129. -/
theorem cell13_arrivals :
    iter 172 15912955666 = 1 ∧ iter 129 143216600993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15912955666 ↔ P 143216600993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15912955666 ≠ iter k 143216600993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1686: u = 11427 + 1686*32768 = 55258275, B = 31828766482, arrivals 116/173. -/
theorem cell14_arrivals :
    iter 116 31828766482 = 1 ∧ iter 173 286458898337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31828766482 ↔ P 286458898337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31828766482 ≠ iter k 286458898337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1686: u = 27811 + 1686*131072 = 221015203, B = 127304757010, arrivals 132/118. -/
theorem cell16_arrivals :
    iter 132 127304757010 = 1 ∧ iter 118 1145742813089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127304757010 ↔ P 1145742813089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 131, value 2. -/
theorem cell16_meet : iter 131 127304757010 = iter 131 1145742813089 := by
  decide +kernel
/-- Cell 17 at j = 1686: u = 224419 + 1686*262144 = 442199203, B = 254706741010, arrivals 203/203. -/
theorem cell17_arrivals :
    iter 203 254706741010 = 1 ∧ iter 203 2292360669089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254706741010 ↔ P 2292360669089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 103, value 6014. -/
theorem cell17_meet : iter 103 254706741010 = iter 103 2292360669089 := by
  decide +kernel
/-- Cell 18 at j = 1686: u = 93347 + 1686*524288 = 884042915, B = 509208719122, arrivals 177/134. -/
theorem cell18_arrivals :
    iter 177 509208719122 = 1 ∧ iter 134 4582878472097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509208719122 ↔ P 4582878472097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 509208719122 ≠ iter k 4582878472097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1686: u = 409824419 + 1686*452984832 = 764142251171, B = 440145936674578, arrivals 155/247. -/
theorem cell28_arrivals :
    iter 155 440145936674578 = 1 ∧ iter 247 3961313430071201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440145936674578 ↔ P 3961313430071201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 440145936674578 = iter 246 3961313430071201 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1686: [0, 3, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1942354 ≠ iter k 17481185 ∧
    iter k 15544594 ≠ iter k 139901345 ∧
    iter k 15912955666 ≠ iter k 143216600993 ∧
    iter k 31828766482 ≠ iter k 286458898337 ∧
    iter k 509208719122 ≠ iter k 4582878472097 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1686
