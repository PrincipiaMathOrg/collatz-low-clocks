set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 921.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 921, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 921 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 921.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ921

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










/-- Cell 0 at j = 921: u = 0 + 921*2 = 1842, B = 1061074, arrivals 71/74. -/
theorem cell0_arrivals :
    iter 71 1061074 = 1 ∧ iter 74 9549665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061074 ↔ P 9549665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1061074 ≠ iter k 9549665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 921: u = 1 + 921*4 = 3685, B = 2122642, arrivals 72/75. -/
theorem cell1_arrivals :
    iter 72 2122642 = 1 ∧ iter 75 19103777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2122642 ↔ P 19103777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2122642 ≠ iter k 19103777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 921: u = 7 + 921*8 = 7375, B = 4248082, arrivals 138/176. -/
theorem cell2_arrivals :
    iter 138 4248082 = 1 ∧ iter 176 38232737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4248082 ↔ P 38232737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 4248082 = iter 175 38232737 := by
  decide +kernel
/-- Cell 3 at j = 921: u = 11 + 921*16 = 14747, B = 8494354, arrivals 131/177. -/
theorem cell3_arrivals :
    iter 131 8494354 = 1 ∧ iter 177 76449185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8494354 ↔ P 76449185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 8494354 = iter 176 76449185 := by
  decide +kernel
/-- Cell 4 at j = 921: u = 19 + 921*32 = 29491, B = 16986898, arrivals 75/102. -/
theorem cell4_arrivals :
    iter 75 16986898 = 1 ∧ iter 102 152882081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16986898 ↔ P 152882081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16986898 ≠ iter k 152882081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 921: u = 3 + 921*64 = 58947, B = 33953554, arrivals 133/152. -/
theorem cell5_arrivals :
    iter 133 33953554 = 1 ∧ iter 152 305581985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33953554 ↔ P 305581985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33953554 ≠ iter k 305581985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 921: u = 99 + 921*128 = 117987, B = 67960594, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 67960594 = 1 ∧ iter 77 611645345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67960594 ↔ P 611645345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 119. -/
theorem cell6_meet : iter 54 67960594 = iter 54 611645345 := by
  decide +kernel
/-- Cell 7 at j = 921: u = 35 + 921*256 = 235811, B = 135827218, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 135827218 = 1 ∧ iter 143 1222444961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135827218 ↔ P 1222444961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 20397089. -/
theorem cell7_meet : iter 17 135827218 = iter 17 1222444961 := by
  decide +kernel
/-- Cell 8 at j = 921: u = 419 + 921*512 = 471971, B = 271855378, arrivals 106/79. -/
theorem cell8_arrivals :
    iter 106 271855378 = 1 ∧ iter 79 2446698401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271855378 ↔ P 2446698401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 271855378 ≠ iter k 2446698401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 921: u = 675 + 921*1024 = 943779, B = 543616786, arrivals 83/107. -/
theorem cell9_arrivals :
    iter 83 543616786 = 1 ∧ iter 107 4892551073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543616786 ↔ P 4892551073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 106, value 2. -/
theorem cell9_meet : iter 106 543616786 = iter 106 4892551073 := by
  decide +kernel
/-- Cell 10 at j = 921: u = 163 + 921*2048 = 1886371, B = 1086549778, arrivals 81/111. -/
theorem cell10_arrivals :
    iter 81 1086549778 = 1 ∧ iter 111 9778948001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086549778 ↔ P 9778948001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 110, value 2. -/
theorem cell10_meet : iter 110 1086549778 = iter 110 9778948001 := by
  decide +kernel
/-- Cell 11 at j = 921: u = 1187 + 921*4096 = 3773603, B = 2173595410, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 2173595410 = 1 ∧ iter 147 19562358689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2173595410 ↔ P 19562358689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 51638681. -/
theorem cell11_meet : iter 26 2173595410 = iter 26 19562358689 := by
  decide +kernel
/-- Cell 12 at j = 921: u = 7331 + 921*8192 = 7552163, B = 4350045970, arrivals 232/232. -/
theorem cell12_arrivals :
    iter 232 4350045970 = 1 ∧ iter 232 39150413729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4350045970 ↔ P 39150413729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 19909577. -/
theorem cell12_meet : iter 68 4350045970 = iter 68 39150413729 := by
  decide +kernel
/-- Cell 13 at j = 921: u = 3235 + 921*16384 = 15092899, B = 8693509906, arrivals 225/355. -/
theorem cell13_arrivals :
    iter 225 8693509906 = 1 ∧ iter 355 78241589153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8693509906 ↔ P 78241589153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 354, value 2. -/
theorem cell13_meet : iter 354 8693509906 = iter 354 78241589153 := by
  decide +kernel
/-- Cell 14 at j = 921: u = 11427 + 921*32768 = 30190755, B = 17389874962, arrivals 88/134. -/
theorem cell14_arrivals :
    iter 88 17389874962 = 1 ∧ iter 134 156508874657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17389874962 ↔ P 156508874657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 17389874962 = iter 133 156508874657 := by
  decide +kernel
/-- Cell 16 at j = 921: u = 27811 + 921*131072 = 120745123, B = 69549190930, arrivals 163/152. -/
theorem cell16_arrivals :
    iter 163 69549190930 = 1 ∧ iter 152 625942718369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69549190930 ↔ P 625942718369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69549190930 ≠ iter k 625942718369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 921: u = 224419 + 921*262144 = 241659043, B = 139195608850, arrivals 229/153. -/
theorem cell17_arrivals :
    iter 229 139195608850 = 1 ∧ iter 153 1252760479649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139195608850 ↔ P 1252760479649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 139195608850 = iter 228 1252760479649 := by
  decide +kernel
/-- Cell 18 at j = 921: u = 93347 + 921*524288 = 482962595, B = 278186454802, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 278186454802 = 1 ∧ iter 138 2503678093217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278186454802 ↔ P 2503678093217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 17683634. -/
theorem cell18_meet : iter 71 278186454802 = iter 71 2503678093217 := by
  decide +kernel
/-- Cell 28 at j = 921: u = 409824419 + 921*452984832 = 417608854691, B = 240542700302098, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 240542700302098 = 1 ∧ iter 243 2164884302718881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240542700302098 ↔ P 2164884302718881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 50226296825. -/
theorem cell28_meet : iter 36 240542700302098 = iter 36 2164884302718881 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 921: [0, 1, 4, 5, 8, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1061074 ≠ iter k 9549665 ∧
    iter k 2122642 ≠ iter k 19103777 ∧
    iter k 16986898 ≠ iter k 152882081 ∧
    iter k 33953554 ≠ iter k 305581985 ∧
    iter k 271855378 ≠ iter k 2446698401 ∧
    iter k 69549190930 ≠ iter k 625942718369 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ921
