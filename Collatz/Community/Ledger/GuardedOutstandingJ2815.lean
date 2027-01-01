set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2815.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2815, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2815 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2815.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2815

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










/-- Cell 0 at j = 2815: u = 0 + 2815*2 = 5630, B = 3242962, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3242962 = 1 ∧ iter 98 29186657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3242962 ↔ P 29186657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 48755. -/
theorem cell0_meet : iter 33 3242962 = iter 33 29186657 := by
  decide +kernel
/-- Cell 1 at j = 2815: u = 1 + 2815*4 = 11261, B = 6486418, arrivals 129/80. -/
theorem cell1_arrivals :
    iter 129 6486418 = 1 ∧ iter 80 58377761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6486418 ↔ P 58377761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6486418 ≠ iter k 58377761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2815: u = 7 + 2815*8 = 22527, B = 12975634, arrivals 111/84. -/
theorem cell2_arrivals :
    iter 111 12975634 = 1 ∧ iter 84 116780705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12975634 ↔ P 116780705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12975634 ≠ iter k 116780705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2815: u = 11 + 2815*16 = 45051, B = 25949458, arrivals 85/158. -/
theorem cell3_arrivals :
    iter 85 25949458 = 1 ∧ iter 158 233545121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25949458 ↔ P 233545121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25949458 ≠ iter k 233545121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2815: u = 19 + 2815*32 = 90099, B = 51897106, arrivals 159/121. -/
theorem cell4_arrivals :
    iter 159 51897106 = 1 ∧ iter 121 467073953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51897106 ↔ P 467073953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 51897106 = iter 158 467073953 := by
  decide +kernel
/-- Cell 5 at j = 2815: u = 3 + 2815*64 = 180163, B = 103773970, arrivals 133/152. -/
theorem cell5_arrivals :
    iter 133 103773970 = 1 ∧ iter 152 933965729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103773970 ↔ P 933965729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103773970 ≠ iter k 933965729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2815: u = 99 + 2815*128 = 360419, B = 207601426, arrivals 161/96. -/
theorem cell6_arrivals :
    iter 161 207601426 = 1 ∧ iter 96 1868412833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207601426 ↔ P 1868412833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 207601426 ≠ iter k 1868412833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2815: u = 35 + 2815*256 = 720675, B = 415108882, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 415108882 = 1 ∧ iter 135 3735979937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415108882 ↔ P 3735979937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 93504962. -/
theorem cell7_meet : iter 18 415108882 = iter 18 3735979937 := by
  decide +kernel
/-- Cell 8 at j = 2815: u = 419 + 2815*512 = 1441699, B = 830418706, arrivals 79/163. -/
theorem cell8_arrivals :
    iter 79 830418706 = 1 ∧ iter 163 7473768353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830418706 ↔ P 7473768353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 830418706 = iter 162 7473768353 := by
  decide +kernel
/-- Cell 9 at j = 2815: u = 675 + 2815*1024 = 2883235, B = 1660743442, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1660743442 = 1 ∧ iter 107 14946690977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1660743442 ↔ P 14946690977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 37451162. -/
theorem cell9_meet : iter 34 1660743442 = iter 34 14946690977 := by
  decide +kernel
/-- Cell 10 at j = 2815: u = 163 + 2815*2048 = 5765283, B = 3320803090, arrivals 92/173. -/
theorem cell10_arrivals :
    iter 92 3320803090 = 1 ∧ iter 173 29887227809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3320803090 ↔ P 29887227809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3320803090 ≠ iter k 29887227809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2815: u = 1187 + 2815*4096 = 11531427, B = 6642102034, arrivals 90/131. -/
theorem cell11_arrivals :
    iter 90 6642102034 = 1 ∧ iter 131 59778918305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6642102034 ↔ P 59778918305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6642102034 ≠ iter k 59778918305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2815: u = 7331 + 2815*8192 = 23067811, B = 13287059218, arrivals 167/213. -/
theorem cell12_arrivals :
    iter 167 13287059218 = 1 ∧ iter 213 119583532961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13287059218 ↔ P 119583532961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 13287059218 = iter 212 119583532961 := by
  decide +kernel
/-- Cell 13 at j = 2815: u = 3235 + 2815*16384 = 46124195, B = 26567536402, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 26567536402 = 1 ∧ iter 160 239107827617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26567536402 ↔ P 239107827617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 505507736. -/
theorem cell13_meet : iter 39 26567536402 = iter 39 239107827617 := by
  decide +kernel
/-- Cell 14 at j = 2815: u = 11427 + 2815*32768 = 92253347, B = 53137927954, arrivals 161/134. -/
theorem cell14_arrivals :
    iter 161 53137927954 = 1 ∧ iter 134 478241351585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53137927954 ↔ P 478241351585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53137927954 ≠ iter k 478241351585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2815: u = 27811 + 2815*131072 = 368995491, B = 212541402898, arrivals 106/263. -/
theorem cell16_arrivals :
    iter 106 212541402898 = 1 ∧ iter 263 1912872626081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212541402898 ↔ P 1912872626081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 212541402898 ≠ iter k 1912872626081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2815: u = 224419 + 2815*262144 = 738159779, B = 425180032786, arrivals 275/237. -/
theorem cell17_arrivals :
    iter 275 425180032786 = 1 ∧ iter 237 3826620295073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425180032786 ↔ P 3826620295073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 274, value 2. -/
theorem cell17_meet : iter 274 425180032786 = iter 274 3826620295073 := by
  decide +kernel
/-- Cell 18 at j = 2815: u = 93347 + 2815*524288 = 1475964067, B = 850155302674, arrivals 165/108. -/
theorem cell18_arrivals :
    iter 165 850155302674 = 1 ∧ iter 108 7651397724065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850155302674 ↔ P 7651397724065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 850155302674 ≠ iter k 7651397724065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2815: u = 409824419 + 2815*452984832 = 1275562126499, B = 734723784863506, arrivals 186/238. -/
theorem cell28_arrivals :
    iter 186 734723784863506 = 1 ∧ iter 238 6612514063771553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734723784863506 ↔ P 6612514063771553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 734723784863506 = iter 237 6612514063771553 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2815: [1, 2, 3, 5, 6, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6486418 ≠ iter k 58377761 ∧
    iter k 12975634 ≠ iter k 116780705 ∧
    iter k 25949458 ≠ iter k 233545121 ∧
    iter k 103773970 ≠ iter k 933965729 ∧
    iter k 207601426 ≠ iter k 1868412833 ∧
    iter k 3320803090 ≠ iter k 29887227809 ∧
    iter k 6642102034 ≠ iter k 59778918305 ∧
    iter k 53137927954 ≠ iter k 478241351585 ∧
    iter k 212541402898 ≠ iter k 1912872626081 ∧
    iter k 850155302674 ≠ iter k 7651397724065 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2815
