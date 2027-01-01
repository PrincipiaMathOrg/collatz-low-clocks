set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3844.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3844, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3844 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3844.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3844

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










/-- Cell 0 at j = 3844: u = 0 + 3844*2 = 7688, B = 4428370, arrivals 73/95. -/
theorem cell0_arrivals :
    iter 73 4428370 = 1 ∧ iter 95 39855329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4428370 ↔ P 39855329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 4428370 = iter 94 39855329 := by
  decide +kernel
/-- Cell 1 at j = 3844: u = 1 + 3844*4 = 15377, B = 8857234, arrivals 82/96. -/
theorem cell1_arrivals :
    iter 82 8857234 = 1 ∧ iter 96 79715105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8857234 ↔ P 79715105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 8857234 = iter 95 79715105 := by
  decide +kernel
/-- Cell 2 at j = 3844: u = 7 + 3844*8 = 30759, B = 17717266, arrivals 129/113. -/
theorem cell2_arrivals :
    iter 129 17717266 = 1 ∧ iter 113 159455393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17717266 ↔ P 159455393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 17717266 = iter 128 159455393 := by
  decide +kernel
/-- Cell 3 at j = 3844: u = 11 + 3844*16 = 61515, B = 35432722, arrivals 225/225. -/
theorem cell3_arrivals :
    iter 225 35432722 = 1 ∧ iter 225 318894497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35432722 ↔ P 318894497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 4454. -/
theorem cell3_meet : iter 135 35432722 = iter 135 318894497 := by
  decide +kernel
/-- Cell 4 at j = 3844: u = 19 + 3844*32 = 123027, B = 70863634, arrivals 226/85. -/
theorem cell4_arrivals :
    iter 226 70863634 = 1 ∧ iter 85 637772705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70863634 ↔ P 637772705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70863634 ≠ iter k 637772705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3844: u = 3 + 3844*64 = 246019, B = 141707026, arrivals 181/200. -/
theorem cell5_arrivals :
    iter 181 141707026 = 1 ∧ iter 200 1275363233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141707026 ↔ P 1275363233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141707026 ≠ iter k 1275363233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3844: u = 99 + 3844*128 = 492131, B = 283467538, arrivals 79/228. -/
theorem cell6_arrivals :
    iter 79 283467538 = 1 ∧ iter 228 2551207841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283467538 ↔ P 2551207841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 283467538 ≠ iter k 2551207841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3844: u = 35 + 3844*256 = 984099, B = 566841106, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 566841106 = 1 ∧ iter 88 5101569953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566841106 ↔ P 5101569953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56748116. -/
theorem cell7_meet : iter 16 566841106 = iter 16 5101569953 := by
  decide +kernel
/-- Cell 8 at j = 3844: u = 419 + 3844*512 = 1968547, B = 1133883154, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1133883154 = 1 ∧ iter 135 10204948385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133883154 ↔ P 10204948385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 159995. -/
theorem cell8_meet : iter 54 1133883154 = iter 54 10204948385 := by
  decide +kernel
/-- Cell 9 at j = 3844: u = 675 + 3844*1024 = 3936931, B = 2267672338, arrivals 231/185. -/
theorem cell9_arrivals :
    iter 231 2267672338 = 1 ∧ iter 185 20409051041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2267672338 ↔ P 20409051041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 230, value 2. -/
theorem cell9_meet : iter 230 2267672338 = iter 230 20409051041 := by
  decide +kernel
/-- Cell 10 at j = 3844: u = 163 + 3844*2048 = 7872675, B = 4534660882, arrivals 137/194. -/
theorem cell10_arrivals :
    iter 137 4534660882 = 1 ∧ iter 194 40811947937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4534660882 ↔ P 40811947937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4534660882 ≠ iter k 40811947937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3844: u = 1187 + 3844*4096 = 15746211, B = 9069817618, arrivals 233/233. -/
theorem cell11_arrivals :
    iter 233 9069817618 = 1 ∧ iter 233 81628358561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9069817618 ↔ P 81628358561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 323211080. -/
theorem cell11_meet : iter 27 9069817618 = iter 27 81628358561 := by
  decide +kernel
/-- Cell 12 at j = 3844: u = 7331 + 3844*8192 = 31497379, B = 18142490386, arrivals 177/280. -/
theorem cell12_arrivals :
    iter 177 18142490386 = 1 ∧ iter 280 163282413473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18142490386 ↔ P 163282413473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18142490386 ≠ iter k 163282413473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3844: u = 3235 + 3844*16384 = 62983331, B = 36278398738, arrivals 108/192. -/
theorem cell13_arrivals :
    iter 108 36278398738 = 1 ∧ iter 192 326505588641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36278398738 ↔ P 326505588641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 36278398738 = iter 191 326505588641 := by
  decide +kernel
/-- Cell 14 at j = 3844: u = 11427 + 3844*32768 = 125971619, B = 72559652626, arrivals 236/198. -/
theorem cell14_arrivals :
    iter 236 72559652626 = 1 ∧ iter 198 653036873633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72559652626 ↔ P 653036873633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 72559652626 = iter 235 653036873633 := by
  decide +kernel
/-- Cell 16 at j = 3844: u = 27811 + 3844*131072 = 503868579, B = 290228301586, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 290228301586 = 1 ∧ iter 143 2612054714273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290228301586 ↔ P 2612054714273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 109204706. -/
theorem cell16_meet : iter 51 290228301586 = iter 51 2612054714273 := by
  decide +kernel
/-- Cell 17 at j = 3844: u = 224419 + 3844*262144 = 1007905955, B = 580553830162, arrivals 112/112. -/
theorem cell17_arrivals :
    iter 112 580553830162 = 1 ∧ iter 112 5224984471457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580553830162 ↔ P 5224984471457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 1919936. -/
theorem cell17_meet : iter 61 580553830162 = iter 61 5224984471457 := by
  decide +kernel
/-- Cell 18 at j = 3844: u = 93347 + 3844*524288 = 2015456419, B = 1160902897426, arrivals 194/202. -/
theorem cell18_arrivals :
    iter 194 1160902897426 = 1 ∧ iter 202 10448126076833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160902897426 ↔ P 10448126076833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1160902897426 = iter 201 10448126076833 := by
  decide +kernel
/-- Cell 28 at j = 3844: u = 409824419 + 3844*452984832 = 1741683518627, B = 1003209706729234, arrivals 291/202. -/
theorem cell28_arrivals :
    iter 291 1003209706729234 = 1 ∧ iter 202 9028887360563105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003209706729234 ↔ P 9028887360563105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1003209706729234 ≠ iter k 9028887360563105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3844: [4, 5, 6, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70863634 ≠ iter k 637772705 ∧
    iter k 141707026 ≠ iter k 1275363233 ∧
    iter k 283467538 ≠ iter k 2551207841 ∧
    iter k 4534660882 ≠ iter k 40811947937 ∧
    iter k 18142490386 ≠ iter k 163282413473 ∧
    iter k 1003209706729234 ≠ iter k 9028887360563105 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3844
