set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3371.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3371, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3371 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3371.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3371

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










/-- Cell 0 at j = 3371: u = 0 + 3371*2 = 6742, B = 3883474, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 3883474 = 1 ∧ iter 68 34951265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3883474 ↔ P 34951265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 5474. -/
theorem cell0_meet : iter 38 3883474 = iter 38 34951265 := by
  decide +kernel
/-- Cell 1 at j = 3371: u = 1 + 3371*4 = 13485, B = 7767442, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 7767442 = 1 ∧ iter 66 69906977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7767442 ↔ P 69906977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 3845. -/
theorem cell1_meet : iter 30 7767442 = iter 30 69906977 := by
  decide +kernel
/-- Cell 2 at j = 3371: u = 7 + 3371*8 = 26975, B = 15537682, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 15537682 = 1 ∧ iter 143 139839137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15537682 ↔ P 139839137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 155729. -/
theorem cell2_meet : iter 32 15537682 = iter 32 139839137 := by
  decide +kernel
/-- Cell 3 at j = 3371: u = 11 + 3371*16 = 53947, B = 31073554, arrivals 71/136. -/
theorem cell3_arrivals :
    iter 71 31073554 = 1 ∧ iter 136 279661985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31073554 ↔ P 279661985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31073554 ≠ iter k 279661985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3371: u = 19 + 3371*32 = 107891, B = 62145298, arrivals 145/107. -/
theorem cell4_arrivals :
    iter 145 62145298 = 1 ∧ iter 107 559307681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62145298 ↔ P 559307681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 62145298 = iter 144 559307681 := by
  decide +kernel
/-- Cell 5 at j = 3371: u = 3 + 3371*64 = 215747, B = 124270354, arrivals 211/122. -/
theorem cell5_arrivals :
    iter 211 124270354 = 1 ∧ iter 122 1118433185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124270354 ↔ P 1118433185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124270354 ≠ iter k 1118433185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3371: u = 99 + 3371*128 = 431587, B = 248594194, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 248594194 = 1 ∧ iter 123 2237347745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248594194 ↔ P 2237347745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 1920008. -/
theorem cell6_meet : iter 72 248594194 = iter 72 2237347745 := by
  decide +kernel
/-- Cell 7 at j = 3371: u = 35 + 3371*256 = 863011, B = 497094418, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 497094418 = 1 ∧ iter 121 4473849761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497094418 ↔ P 4473849761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 251938208. -/
theorem cell7_meet : iter 20 497094418 = iter 20 4473849761 := by
  decide +kernel
/-- Cell 8 at j = 3371: u = 419 + 3371*512 = 1726371, B = 994389778, arrivals 149/195. -/
theorem cell8_arrivals :
    iter 149 994389778 = 1 ∧ iter 195 8949508001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994389778 ↔ P 8949508001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 994389778 = iter 194 8949508001 := by
  decide +kernel
/-- Cell 9 at j = 3371: u = 675 + 3371*1024 = 3452579, B = 1988685586, arrivals 126/150. -/
theorem cell9_arrivals :
    iter 126 1988685586 = 1 ∧ iter 150 17898170273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1988685586 ↔ P 17898170273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 1988685586 = iter 149 17898170273 := by
  decide +kernel
/-- Cell 10 at j = 3371: u = 163 + 3371*2048 = 6903971, B = 3976687378, arrivals 105/124. -/
theorem cell10_arrivals :
    iter 105 3976687378 = 1 ∧ iter 124 35790186401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3976687378 ↔ P 35790186401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3976687378 ≠ iter k 35790186401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3371: u = 1187 + 3371*4096 = 13808803, B = 7953870610, arrivals 106/217. -/
theorem cell11_arrivals :
    iter 106 7953870610 = 1 ∧ iter 217 71584835489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7953870610 ↔ P 71584835489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7953870610 ≠ iter k 71584835489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3371: u = 7331 + 3371*8192 = 27622563, B = 15910596370, arrivals 199/115. -/
theorem cell12_arrivals :
    iter 199 15910596370 = 1 ∧ iter 115 143195367329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15910596370 ↔ P 143195367329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 15910596370 = iter 198 143195367329 := by
  decide +kernel
/-- Cell 13 at j = 3371: u = 3235 + 3371*16384 = 55233699, B = 31814610706, arrivals 146/238. -/
theorem cell13_arrivals :
    iter 146 31814610706 = 1 ∧ iter 238 286331496353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31814610706 ↔ P 286331496353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 31814610706 = iter 237 286331496353 := by
  decide +kernel
/-- Cell 14 at j = 3371: u = 11427 + 3371*32768 = 110472355, B = 63632076562, arrivals 131/212. -/
theorem cell14_arrivals :
    iter 131 63632076562 = 1 ∧ iter 212 572688689057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63632076562 ↔ P 572688689057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63632076562 ≠ iter k 572688689057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3371: u = 27811 + 3371*131072 = 441871523, B = 254517997330, arrivals 165/111. -/
theorem cell16_arrivals :
    iter 165 254517997330 = 1 ∧ iter 111 2290661975969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254517997330 ↔ P 2290661975969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 254517997330 = iter 164 2290661975969 := by
  decide +kernel
/-- Cell 17 at j = 3371: u = 224419 + 3371*262144 = 883911843, B = 509133221650, arrivals 204/250. -/
theorem cell17_arrivals :
    iter 204 509133221650 = 1 ∧ iter 250 4582198994849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509133221650 ↔ P 4582198994849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 509133221650 = iter 249 4582198994849 := by
  decide +kernel
/-- Cell 18 at j = 3371: u = 93347 + 3371*524288 = 1767468195, B = 1018061680402, arrivals 113/235. -/
theorem cell18_arrivals :
    iter 113 1018061680402 = 1 ∧ iter 235 9162555123617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018061680402 ↔ P 9162555123617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 1018061680402 = iter 234 9162555123617 := by
  decide +kernel
/-- Cell 28 at j = 3371: u = 409824419 + 3371*452984832 = 1527421693091, B = 879794895220498, arrivals 259/172. -/
theorem cell28_arrivals :
    iter 259 879794895220498 = 1 ∧ iter 172 7918154056984481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879794895220498 ↔ P 7918154056984481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 879794895220498 ≠ iter k 7918154056984481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3371: [3, 5, 10, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31073554 ≠ iter k 279661985 ∧
    iter k 124270354 ≠ iter k 1118433185 ∧
    iter k 3976687378 ≠ iter k 35790186401 ∧
    iter k 7953870610 ≠ iter k 71584835489 ∧
    iter k 63632076562 ≠ iter k 572688689057 ∧
    iter k 879794895220498 ≠ iter k 7918154056984481 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3371
