set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1694.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1694, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1694 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1694.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1694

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










/-- Cell 0 at j = 1694: u = 0 + 1694*2 = 3388, B = 1951570, arrivals 102/159. -/
theorem cell0_arrivals :
    iter 102 1951570 = 1 ∧ iter 159 17564129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1951570 ↔ P 17564129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1951570 ≠ iter k 17564129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1694: u = 1 + 1694*4 = 6777, B = 3903634, arrivals 103/103. -/
theorem cell1_arrivals :
    iter 103 3903634 = 1 ∧ iter 103 35132705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3903634 ↔ P 35132705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 1112879. -/
theorem cell1_meet : iter 24 3903634 = iter 24 35132705 := by
  decide +kernel
/-- Cell 2 at j = 1694: u = 7 + 1694*8 = 13559, B = 7810066, arrivals 161/188. -/
theorem cell2_arrivals :
    iter 161 7810066 = 1 ∧ iter 188 70290593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7810066 ↔ P 70290593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7810066 ≠ iter k 70290593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1694: u = 11 + 1694*16 = 27115, B = 15618322, arrivals 151/124. -/
theorem cell3_arrivals :
    iter 151 15618322 = 1 ∧ iter 124 140564897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15618322 ↔ P 140564897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15618322 ≠ iter k 140564897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1694: u = 19 + 1694*32 = 54227, B = 31234834, arrivals 152/90. -/
theorem cell4_arrivals :
    iter 152 31234834 = 1 ∧ iter 90 281113505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31234834 ↔ P 281113505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 31234834 = iter 151 281113505 := by
  decide +kernel
/-- Cell 5 at j = 1694: u = 3 + 1694*64 = 108419, B = 62449426, arrivals 91/91. -/
theorem cell5_arrivals :
    iter 91 62449426 = 1 ∧ iter 91 562044833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62449426 ↔ P 562044833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 74, value 497. -/
theorem cell5_meet : iter 74 62449426 = iter 74 562044833 := by
  decide +kernel
/-- Cell 6 at j = 1694: u = 99 + 1694*128 = 216931, B = 124952338, arrivals 122/211. -/
theorem cell6_arrivals :
    iter 122 124952338 = 1 ∧ iter 211 1124571041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124952338 ↔ P 1124571041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 124952338 ≠ iter k 1124571041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1694: u = 35 + 1694*256 = 433699, B = 249810706, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 249810706 = 1 ∧ iter 93 2248296353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249810706 ↔ P 2248296353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 70, value 3530. -/
theorem cell7_meet : iter 70 249810706 = iter 70 2248296353 := by
  decide +kernel
/-- Cell 8 at j = 1694: u = 419 + 1694*512 = 867747, B = 499822354, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 499822354 = 1 ∧ iter 167 4498401185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499822354 ↔ P 4498401185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 56293508. -/
theorem cell8_meet : iter 19 499822354 = iter 19 4498401185 := by
  decide +kernel
/-- Cell 9 at j = 1694: u = 675 + 1694*1024 = 1735331, B = 999550738, arrivals 141/157. -/
theorem cell9_arrivals :
    iter 141 999550738 = 1 ∧ iter 157 8995956641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999550738 ↔ P 8995956641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 156, value 2. -/
theorem cell9_meet : iter 156 999550738 = iter 156 8995956641 := by
  decide +kernel
/-- Cell 10 at j = 1694: u = 163 + 1694*2048 = 3469475, B = 1998417682, arrivals 96/226. -/
theorem cell10_arrivals :
    iter 96 1998417682 = 1 ∧ iter 226 17985759137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1998417682 ↔ P 17985759137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 225, value 2. -/
theorem cell10_meet : iter 225 1998417682 = iter 225 17985759137 := by
  decide +kernel
/-- Cell 11 at j = 1694: u = 1187 + 1694*4096 = 6939811, B = 3997331218, arrivals 97/97. -/
theorem cell11_arrivals :
    iter 97 3997331218 = 1 ∧ iter 97 35975980961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3997331218 ↔ P 35975980961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 2816975. -/
theorem cell11_meet : iter 39 3997331218 = iter 39 35975980961 := by
  decide +kernel
/-- Cell 12 at j = 1694: u = 7331 + 1694*8192 = 13884579, B = 7997517586, arrivals 98/114. -/
theorem cell12_arrivals :
    iter 98 7997517586 = 1 ∧ iter 114 71977658273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7997517586 ↔ P 71977658273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 113, value 2. -/
theorem cell12_meet : iter 113 7997517586 = iter 113 71977658273 := by
  decide +kernel
/-- Cell 13 at j = 1694: u = 3235 + 1694*16384 = 27757731, B = 15988453138, arrivals 226/226. -/
theorem cell13_arrivals :
    iter 226 15988453138 = 1 ∧ iter 226 143896078241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15988453138 ↔ P 143896078241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 6860342. -/
theorem cell13_meet : iter 73 15988453138 = iter 73 143896078241 := by
  decide +kernel
/-- Cell 14 at j = 1694: u = 11427 + 1694*32768 = 55520419, B = 31979761426, arrivals 100/130. -/
theorem cell14_arrivals :
    iter 100 31979761426 = 1 ∧ iter 130 287817852833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31979761426 ↔ P 287817852833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 129, value 2. -/
theorem cell14_meet : iter 129 31979761426 = iter 129 287817852833 := by
  decide +kernel
/-- Cell 16 at j = 1694: u = 27811 + 1694*131072 = 222063779, B = 127908736786, arrivals 132/202. -/
theorem cell16_arrivals :
    iter 132 127908736786 = 1 ∧ iter 202 1151178631073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127908736786 ↔ P 1151178631073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 127908736786 = iter 201 1151178631073 := by
  decide +kernel
/-- Cell 17 at j = 1694: u = 224419 + 1694*262144 = 444296355, B = 255914700562, arrivals 165/306. -/
theorem cell17_arrivals :
    iter 165 255914700562 = 1 ∧ iter 306 2303232305057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255914700562 ↔ P 2303232305057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 255914700562 ≠ iter k 2303232305057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1694: u = 93347 + 1694*524288 = 888237219, B = 511624638226, arrivals 231/188. -/
theorem cell18_arrivals :
    iter 231 511624638226 = 1 ∧ iter 188 4604621744033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511624638226 ↔ P 4604621744033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 511624638226 ≠ iter k 4604621744033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1694: u = 409824419 + 1694*452984832 = 767766129827, B = 442233290780434, arrivals 236/239. -/
theorem cell28_arrivals :
    iter 236 442233290780434 = 1 ∧ iter 239 3980099617023905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442233290780434 ↔ P 3980099617023905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 442233290780434 ≠ iter k 3980099617023905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1694: [0, 2, 3, 6, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1951570 ≠ iter k 17564129 ∧
    iter k 7810066 ≠ iter k 70290593 ∧
    iter k 15618322 ≠ iter k 140564897 ∧
    iter k 124952338 ≠ iter k 1124571041 ∧
    iter k 255914700562 ≠ iter k 2303232305057 ∧
    iter k 511624638226 ≠ iter k 4604621744033 ∧
    iter k 442233290780434 ≠ iter k 3980099617023905 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1694
