set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 94.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 94, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 94 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 94.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ94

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










/-- Cell 0 at j = 94: u = 0 + 94*2 = 188, B = 108370, arrivals 120/120. -/
theorem cell0_arrivals :
    iter 120 108370 = 1 ∧ iter 120 975329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108370 ↔ P 975329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 218. -/
theorem cell0_meet : iter 47 108370 = iter 47 975329 := by
  decide +kernel
/-- Cell 1 at j = 94: u = 1 + 94*4 = 377, B = 217234, arrivals 121/102. -/
theorem cell1_arrivals :
    iter 121 217234 = 1 ∧ iter 102 1955105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217234 ↔ P 1955105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 217234 ≠ iter k 1955105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 94: u = 7 + 94*8 = 759, B = 437266, arrivals 95/225. -/
theorem cell2_arrivals :
    iter 95 437266 = 1 ∧ iter 225 3935393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437266 ↔ P 3935393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 224, value 2. -/
theorem cell2_meet : iter 224 437266 = iter 224 3935393 := by
  decide +kernel
/-- Cell 3 at j = 94: u = 11 + 94*16 = 1515, B = 872722, arrivals 142/66. -/
theorem cell3_arrivals :
    iter 142 872722 = 1 ∧ iter 66 7854497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872722 ↔ P 7854497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 872722 = iter 141 7854497 := by
  decide +kernel
/-- Cell 4 at j = 94: u = 19 + 94*32 = 3027, B = 1743634, arrivals 105/143. -/
theorem cell4_arrivals :
    iter 105 1743634 = 1 ∧ iter 143 15692705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1743634 ↔ P 15692705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 1743634 = iter 142 15692705 := by
  decide +kernel
/-- Cell 5 at j = 94: u = 3 + 94*64 = 6019, B = 3467026, arrivals 125/120. -/
theorem cell5_arrivals :
    iter 125 3467026 = 1 ∧ iter 120 31203233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3467026 ↔ P 31203233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3467026 ≠ iter k 31203233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 94: u = 99 + 94*128 = 12131, B = 6987538, arrivals 99/137. -/
theorem cell6_arrivals :
    iter 99 6987538 = 1 ∧ iter 137 62887841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6987538 ↔ P 62887841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 6987538 = iter 136 62887841 := by
  decide +kernel
/-- Cell 7 at j = 94: u = 35 + 94*256 = 24099, B = 13881106, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 13881106 = 1 ∧ iter 92 124929953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13881106 ↔ P 124929953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 75, value 497. -/
theorem cell7_meet : iter 75 13881106 = iter 75 124929953 := by
  decide +kernel
/-- Cell 8 at j = 94: u = 419 + 94*512 = 48547, B = 27963154, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 27963154 = 1 ∧ iter 174 251668385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27963154 ↔ P 251668385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 3149408. -/
theorem cell8_meet : iter 19 27963154 = iter 19 251668385 := by
  decide +kernel
/-- Cell 9 at j = 94: u = 675 + 94*1024 = 96931, B = 55832338, arrivals 148/137. -/
theorem cell9_arrivals :
    iter 148 55832338 = 1 ∧ iter 137 502491041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55832338 ↔ P 502491041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 55832338 ≠ iter k 502491041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 94: u = 163 + 94*2048 = 192675, B = 110980882, arrivals 92/141. -/
theorem cell10_arrivals :
    iter 92 110980882 = 1 ∧ iter 141 998827937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110980882 ↔ P 998827937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 110980882 ≠ iter k 998827937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 94: u = 1187 + 94*4096 = 386211, B = 222457618, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 222457618 = 1 ∧ iter 139 2002118561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222457618 ↔ P 2002118561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 1761662. -/
theorem cell11_meet : iter 26 222457618 = iter 26 2002118561 := by
  decide +kernel
/-- Cell 12 at j = 94: u = 7331 + 94*8192 = 777379, B = 447770386, arrivals 86/143. -/
theorem cell12_arrivals :
    iter 86 447770386 = 1 ∧ iter 143 4029933473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447770386 ↔ P 4029933473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 447770386 ≠ iter k 4029933473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 94: u = 3235 + 94*16384 = 1543331, B = 888958738, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 888958738 = 1 ∧ iter 114 8000628641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888958738 ↔ P 8000628641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 1415. -/
theorem cell13_meet : iter 89 888958738 = iter 89 8000628641 := by
  decide +kernel
/-- Cell 14 at j = 94: u = 11427 + 94*32768 = 3091619, B = 1780772626, arrivals 199/126. -/
theorem cell14_arrivals :
    iter 199 1780772626 = 1 ∧ iter 126 16026953633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1780772626 ↔ P 16026953633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1780772626 ≠ iter k 16026953633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 94: u = 27811 + 94*131072 = 12348579, B = 7112781586, arrivals 163/182. -/
theorem cell16_arrivals :
    iter 163 7112781586 = 1 ∧ iter 182 64015034273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7112781586 ↔ P 64015034273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7112781586 ≠ iter k 64015034273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 94: u = 224419 + 94*262144 = 24865955, B = 14322790162, arrivals 183/113. -/
theorem cell17_arrivals :
    iter 183 14322790162 = 1 ∧ iter 113 128905111457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14322790162 ↔ P 128905111457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 14322790162 = iter 182 128905111457 := by
  decide +kernel
/-- Cell 18 at j = 94: u = 93347 + 94*524288 = 49376419, B = 28440817426, arrivals 149/203. -/
theorem cell18_arrivals :
    iter 149 28440817426 = 1 ∧ iter 203 255967356833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28440817426 ↔ P 255967356833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 28440817426 = iter 202 255967356833 := by
  decide +kernel
/-- Cell 28 at j = 94: u = 409824419 + 94*452984832 = 42990398627, B = 24762469609234, arrivals 227/311. -/
theorem cell28_arrivals :
    iter 227 24762469609234 = 1 ∧ iter 311 222862226483105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24762469609234 ↔ P 222862226483105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 310, value 2. -/
theorem cell28_meet : iter 310 24762469609234 = iter 310 222862226483105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 94: [1, 5, 9, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 217234 ≠ iter k 1955105 ∧
    iter k 3467026 ≠ iter k 31203233 ∧
    iter k 55832338 ≠ iter k 502491041 ∧
    iter k 110980882 ≠ iter k 998827937 ∧
    iter k 447770386 ≠ iter k 4029933473 ∧
    iter k 1780772626 ≠ iter k 16026953633 ∧
    iter k 7112781586 ≠ iter k 64015034273 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ94
