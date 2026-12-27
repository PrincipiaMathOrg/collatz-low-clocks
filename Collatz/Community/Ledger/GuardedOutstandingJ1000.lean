set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1000.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1000, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1000 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1000.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1000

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










/-- Cell 0 at j = 1000: u = 0 + 1000*2 = 2000, B = 1152082, arrivals 125/163. -/
theorem cell0_arrivals :
    iter 125 1152082 = 1 ∧ iter 163 10368737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152082 ↔ P 10368737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 1152082 = iter 162 10368737 := by
  decide +kernel
/-- Cell 1 at j = 1000: u = 1 + 1000*4 = 4001, B = 2304658, arrivals 137/72. -/
theorem cell1_arrivals :
    iter 137 2304658 = 1 ∧ iter 72 20741921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2304658 ↔ P 20741921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2304658 ≠ iter k 20741921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1000: u = 7 + 1000*8 = 8007, B = 4612114, arrivals 165/192. -/
theorem cell2_arrivals :
    iter 165 4612114 = 1 ∧ iter 192 41509025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4612114 ↔ P 41509025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4612114 ≠ iter k 41509025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1000: u = 11 + 1000*16 = 16011, B = 9222418, arrivals 147/109. -/
theorem cell3_arrivals :
    iter 147 9222418 = 1 ∧ iter 109 83001761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9222418 ↔ P 83001761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 9222418 = iter 146 83001761 := by
  decide +kernel
/-- Cell 4 at j = 1000: u = 19 + 1000*32 = 32019, B = 18443026, arrivals 167/110. -/
theorem cell4_arrivals :
    iter 167 18443026 = 1 ∧ iter 110 165987233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18443026 ↔ P 165987233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18443026 ≠ iter k 165987233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1000: u = 3 + 1000*64 = 64003, B = 36865810, arrivals 168/76. -/
theorem cell5_arrivals :
    iter 168 36865810 = 1 ∧ iter 76 331792289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36865810 ↔ P 331792289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 36865810 = iter 167 331792289 := by
  decide +kernel
/-- Cell 6 at j = 1000: u = 99 + 1000*128 = 128099, B = 73785106, arrivals 131/150. -/
theorem cell6_arrivals :
    iter 131 73785106 = 1 ∧ iter 150 664065953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73785106 ↔ P 664065953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 73785106 ≠ iter k 664065953 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1000: u = 35 + 1000*256 = 256035, B = 147476242, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 147476242 = 1 ∧ iter 170 1327286177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147476242 ↔ P 1327286177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14764277. -/
theorem cell7_meet : iter 16 147476242 = iter 16 1327286177 := by
  decide +kernel
/-- Cell 8 at j = 1000: u = 419 + 1000*512 = 512419, B = 295153426, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 295153426 = 1 ∧ iter 171 2656380833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295153426 ↔ P 2656380833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 22161503. -/
theorem cell8_meet : iter 18 295153426 = iter 18 2656380833 := by
  decide +kernel
/-- Cell 9 at j = 1000: u = 675 + 1000*1024 = 1024675, B = 590212882, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 590212882 = 1 ∧ iter 134 5311915937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590212882 ↔ P 5311915937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 18695792. -/
theorem cell9_meet : iter 24 590212882 = iter 24 5311915937 := by
  decide +kernel
/-- Cell 10 at j = 1000: u = 163 + 1000*2048 = 2048163, B = 1179741970, arrivals 154/203. -/
theorem cell10_arrivals :
    iter 154 1179741970 = 1 ∧ iter 203 10617677729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179741970 ↔ P 10617677729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1179741970 ≠ iter k 10617677729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1000: u = 1187 + 1000*4096 = 4097187, B = 2359979794, arrivals 131/147. -/
theorem cell11_arrivals :
    iter 131 2359979794 = 1 ∧ iter 147 21239818145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2359979794 ↔ P 21239818145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 2359979794 = iter 146 21239818145 := by
  decide +kernel
/-- Cell 12 at j = 1000: u = 7331 + 1000*8192 = 8199331, B = 4722814738, arrivals 132/221. -/
theorem cell12_arrivals :
    iter 132 4722814738 = 1 ∧ iter 221 42505332641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4722814738 ↔ P 42505332641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4722814738 ≠ iter k 42505332641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1000: u = 3235 + 1000*16384 = 16387235, B = 9439047442, arrivals 111/195. -/
theorem cell13_arrivals :
    iter 111 9439047442 = 1 ∧ iter 195 84951426977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9439047442 ↔ P 84951426977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 9439047442 = iter 194 84951426977 := by
  decide +kernel
/-- Cell 14 at j = 1000: u = 11427 + 1000*32768 = 32779427, B = 18880950034, arrivals 177/185. -/
theorem cell14_arrivals :
    iter 177 18880950034 = 1 ∧ iter 185 169928550305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18880950034 ↔ P 169928550305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 18880950034 = iter 184 169928550305 := by
  decide +kernel
/-- Cell 16 at j = 1000: u = 27811 + 1000*131072 = 131099811, B = 75513491218, arrivals 179/198. -/
theorem cell16_arrivals :
    iter 179 75513491218 = 1 ∧ iter 198 679621420961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75513491218 ↔ P 679621420961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 75513491218 ≠ iter k 679621420961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1000: u = 224419 + 1000*262144 = 262368419, B = 151124209426, arrivals 153/245. -/
theorem cell17_arrivals :
    iter 153 151124209426 = 1 ∧ iter 245 1360117884833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151124209426 ↔ P 1360117884833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 151124209426 = iter 244 1360117884833 := by
  decide +kernel
/-- Cell 18 at j = 1000: u = 93347 + 1000*524288 = 524381347, B = 302043655954, arrivals 89/89. -/
theorem cell18_arrivals :
    iter 89 302043655954 = 1 ∧ iter 89 2718392903585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302043655954 ↔ P 2718392903585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 1403093. -/
theorem cell18_meet : iter 51 302043655954 = iter 51 2718392903585 := by
  decide +kernel
/-- Cell 28 at j = 1000: u = 409824419 + 1000*452984832 = 453394656419, B = 261155322097426, arrivals 316/316. -/
theorem cell28_arrivals :
    iter 316 261155322097426 = 1 ∧ iter 316 2350397898876833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261155322097426 ↔ P 2350397898876833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 1492405224950. -/
theorem cell28_meet : iter 55 261155322097426 = iter 55 2350397898876833 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1000: [1, 2, 4, 6, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2304658 ≠ iter k 20741921 ∧
    iter k 4612114 ≠ iter k 41509025 ∧
    iter k 18443026 ≠ iter k 165987233 ∧
    iter k 73785106 ≠ iter k 664065953 ∧
    iter k 1179741970 ≠ iter k 10617677729 ∧
    iter k 4722814738 ≠ iter k 42505332641 ∧
    iter k 75513491218 ≠ iter k 679621420961 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1000
