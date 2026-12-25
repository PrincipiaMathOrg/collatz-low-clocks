set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 839.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 839, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 839 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 839.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ839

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










/-- Cell 0 at j = 839: u = 0 + 839*2 = 1678, B = 966610, arrivals 82/112. -/
theorem cell0_arrivals :
    iter 82 966610 = 1 ∧ iter 112 8699489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966610 ↔ P 8699489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 966610 = iter 111 8699489 := by
  decide +kernel
/-- Cell 1 at j = 839: u = 1 + 839*4 = 3357, B = 1933714, arrivals 94/178. -/
theorem cell1_arrivals :
    iter 94 1933714 = 1 ∧ iter 178 17403425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1933714 ↔ P 17403425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 177, value 2. -/
theorem cell1_meet : iter 177 1933714 = iter 177 17403425 := by
  decide +kernel
/-- Cell 2 at j = 839: u = 7 + 839*8 = 6719, B = 3870226, arrivals 141/141. -/
theorem cell2_arrivals :
    iter 141 3870226 = 1 ∧ iter 141 34832033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3870226 ↔ P 34832033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 827516. -/
theorem cell2_meet : iter 26 3870226 = iter 26 34832033 := by
  decide +kernel
/-- Cell 3 at j = 839: u = 11 + 839*16 = 13435, B = 7738642, arrivals 115/58. -/
theorem cell3_arrivals :
    iter 115 7738642 = 1 ∧ iter 58 69647777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7738642 ↔ P 69647777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7738642 ≠ iter k 69647777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 839: u = 19 + 839*32 = 26867, B = 15475474, arrivals 78/124. -/
theorem cell4_arrivals :
    iter 78 15475474 = 1 ∧ iter 124 139279265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15475474 ↔ P 139279265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 15475474 = iter 123 139279265 := by
  decide +kernel
/-- Cell 5 at j = 839: u = 3 + 839*64 = 53699, B = 30930706, arrivals 125/144. -/
theorem cell5_arrivals :
    iter 125 30930706 = 1 ∧ iter 144 278376353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30930706 ↔ P 278376353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30930706 ≠ iter k 278376353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 839: u = 99 + 839*128 = 107491, B = 61914898, arrivals 145/91. -/
theorem cell6_arrivals :
    iter 145 61914898 = 1 ∧ iter 91 557234081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61914898 ↔ P 557234081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 61914898 = iter 144 557234081 := by
  decide +kernel
/-- Cell 7 at j = 839: u = 35 + 839*256 = 214819, B = 123735826, arrivals 138/89. -/
theorem cell7_arrivals :
    iter 138 123735826 = 1 ∧ iter 89 1113622433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123735826 ↔ P 1113622433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 123735826 ≠ iter k 1113622433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 839: u = 419 + 839*512 = 429987, B = 247672594, arrivals 93/90. -/
theorem cell8_arrivals :
    iter 93 247672594 = 1 ∧ iter 90 2229053345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247672594 ↔ P 2229053345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 247672594 ≠ iter k 2229053345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 839: u = 675 + 839*1024 = 859811, B = 495251218, arrivals 121/94. -/
theorem cell9_arrivals :
    iter 121 495251218 = 1 ∧ iter 94 4457260961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495251218 ↔ P 4457260961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 495251218 ≠ iter k 4457260961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 839: u = 163 + 839*2048 = 1718435, B = 989818642, arrivals 122/130. -/
theorem cell10_arrivals :
    iter 122 989818642 = 1 ∧ iter 130 8908367777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989818642 ↔ P 8908367777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 989818642 = iter 129 8908367777 := by
  decide +kernel
/-- Cell 11 at j = 839: u = 1187 + 839*4096 = 3437731, B = 1980133138, arrivals 158/188. -/
theorem cell11_arrivals :
    iter 158 1980133138 = 1 ∧ iter 188 17821198241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1980133138 ↔ P 17821198241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 1980133138 = iter 187 17821198241 := by
  decide +kernel
/-- Cell 12 at j = 839: u = 7331 + 839*8192 = 6880419, B = 3963121426, arrivals 97/132. -/
theorem cell12_arrivals :
    iter 97 3963121426 = 1 ∧ iter 132 35668092833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3963121426 ↔ P 35668092833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3963121426 ≠ iter k 35668092833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 839: u = 3235 + 839*16384 = 13749411, B = 7919660818, arrivals 95/133. -/
theorem cell13_arrivals :
    iter 95 7919660818 = 1 ∧ iter 133 71276947361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7919660818 ↔ P 71276947361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 2. -/
theorem cell13_meet : iter 132 7919660818 = iter 132 71276947361 := by
  decide +kernel
/-- Cell 14 at j = 839: u = 11427 + 839*32768 = 27503779, B = 15842176786, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 15842176786 = 1 ∧ iter 134 142579591073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15842176786 ↔ P 142579591073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 1496. -/
theorem cell14_meet : iter 101 15842176786 = iter 101 142579591073 := by
  decide +kernel
/-- Cell 16 at j = 839: u = 27811 + 839*131072 = 109997219, B = 63358398226, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 63358398226 = 1 ∧ iter 136 570225584033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63358398226 ↔ P 570225584033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 476261714. -/
theorem cell16_meet : iter 34 63358398226 = iter 34 570225584033 := by
  decide +kernel
/-- Cell 17 at j = 839: u = 224419 + 839*262144 = 220163235, B = 126814023442, arrivals 156/202. -/
theorem cell17_arrivals :
    iter 156 126814023442 = 1 ∧ iter 202 1141326210977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126814023442 ↔ P 1141326210977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 126814023442 = iter 201 1141326210977 := by
  decide +kernel
/-- Cell 18 at j = 839: u = 93347 + 839*524288 = 439970979, B = 253423283986, arrivals 138/203. -/
theorem cell18_arrivals :
    iter 138 253423283986 = 1 ∧ iter 203 2280809555873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253423283986 ↔ P 2280809555873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 253423283986 ≠ iter k 2280809555873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 839: u = 409824419 + 839*452984832 = 380464098467, B = 219147320717074, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 219147320717074 = 1 ∧ iter 219 1972325886453665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219147320717074 ↔ P 1972325886453665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 276419. -/
theorem cell28_meet : iter 131 219147320717074 = iter 131 1972325886453665 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 839: [3, 5, 7, 8, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7738642 ≠ iter k 69647777 ∧
    iter k 30930706 ≠ iter k 278376353 ∧
    iter k 123735826 ≠ iter k 1113622433 ∧
    iter k 247672594 ≠ iter k 2229053345 ∧
    iter k 495251218 ≠ iter k 4457260961 ∧
    iter k 3963121426 ≠ iter k 35668092833 ∧
    iter k 253423283986 ≠ iter k 2280809555873 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ839
