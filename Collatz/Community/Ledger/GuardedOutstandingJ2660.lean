set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2660.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2660, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2660 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2660.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2660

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










/-- Cell 0 at j = 2660: u = 0 + 2660*2 = 5320, B = 3064402, arrivals 47/74. -/
theorem cell0_arrivals :
    iter 47 3064402 = 1 ∧ iter 74 27579617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3064402 ↔ P 27579617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3064402 ≠ iter k 27579617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2660: u = 1 + 2660*4 = 10641, B = 6129298, arrivals 148/194. -/
theorem cell1_arrivals :
    iter 148 6129298 = 1 ∧ iter 194 55163681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6129298 ↔ P 55163681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 6129298 = iter 193 55163681 := by
  decide +kernel
/-- Cell 2 at j = 2660: u = 7 + 2660*8 = 21287, B = 12261394, arrivals 149/141. -/
theorem cell2_arrivals :
    iter 149 12261394 = 1 ∧ iter 141 110352545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12261394 ↔ P 110352545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12261394 = iter 148 110352545 := by
  decide +kernel
/-- Cell 3 at j = 2660: u = 11 + 2660*16 = 42571, B = 24520978, arrivals 188/215. -/
theorem cell3_arrivals :
    iter 188 24520978 = 1 ∧ iter 215 220688801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24520978 ↔ P 220688801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24520978 ≠ iter k 220688801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2660: u = 19 + 2660*32 = 85139, B = 49040146, arrivals 216/189. -/
theorem cell4_arrivals :
    iter 216 49040146 = 1 ∧ iter 189 441361313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49040146 ↔ P 441361313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49040146 ≠ iter k 441361313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2660: u = 3 + 2660*64 = 170243, B = 98060050, arrivals 125/114. -/
theorem cell5_arrivals :
    iter 125 98060050 = 1 ∧ iter 114 882540449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98060050 ↔ P 882540449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98060050 ≠ iter k 882540449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2660: u = 99 + 2660*128 = 340579, B = 196173586, arrivals 199/172. -/
theorem cell6_arrivals :
    iter 199 196173586 = 1 ∧ iter 172 1765562273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196173586 ↔ P 1765562273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 196173586 ≠ iter k 1765562273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2660: u = 35 + 2660*256 = 680995, B = 392253202, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 392253202 = 1 ∧ iter 81 3530278817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392253202 ↔ P 3530278817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39269612. -/
theorem cell7_meet : iter 16 392253202 = iter 16 3530278817 := by
  decide +kernel
/-- Cell 8 at j = 2660: u = 419 + 2660*512 = 1362339, B = 784707346, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 784707346 = 1 ∧ iter 166 7062366113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784707346 ↔ P 7062366113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 41945627. -/
theorem cell8_meet : iter 28 784707346 = iter 28 7062366113 := by
  decide +kernel
/-- Cell 9 at j = 2660: u = 675 + 2660*1024 = 2724515, B = 1569320722, arrivals 221/221. -/
theorem cell9_arrivals :
    iter 221 1569320722 = 1 ∧ iter 221 14123886497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1569320722 ↔ P 14123886497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 3422. -/
theorem cell9_meet : iter 125 1569320722 = iter 125 14123886497 := by
  decide +kernel
/-- Cell 10 at j = 2660: u = 163 + 2660*2048 = 5447843, B = 3137957650, arrivals 130/222. -/
theorem cell10_arrivals :
    iter 130 3137957650 = 1 ∧ iter 222 28241618849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3137957650 ↔ P 28241618849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3137957650 = iter 221 28241618849 := by
  decide +kernel
/-- Cell 11 at j = 2660: u = 1187 + 2660*4096 = 10896547, B = 6276411154, arrivals 120/150. -/
theorem cell11_arrivals :
    iter 120 6276411154 = 1 ∧ iter 150 56487700385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6276411154 ↔ P 56487700385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 6276411154 = iter 149 56487700385 := by
  decide +kernel
/-- Cell 12 at j = 2660: u = 7331 + 2660*8192 = 21798051, B = 12555677458, arrivals 197/197. -/
theorem cell12_arrivals :
    iter 197 12555677458 = 1 ∧ iter 197 113001097121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12555677458 ↔ P 113001097121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 98, value 3161. -/
theorem cell12_meet : iter 98 12555677458 = iter 98 113001097121 := by
  decide +kernel
/-- Cell 13 at j = 2660: u = 3235 + 2660*16384 = 43584675, B = 25104772882, arrivals 225/122. -/
theorem cell13_arrivals :
    iter 225 25104772882 = 1 ∧ iter 122 225942955937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25104772882 ↔ P 225942955937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25104772882 ≠ iter k 225942955937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2660: u = 11427 + 2660*32768 = 87174307, B = 50212400914, arrivals 226/169. -/
theorem cell14_arrivals :
    iter 226 50212400914 = 1 ∧ iter 169 451911608225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50212400914 ↔ P 451911608225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50212400914 ≠ iter k 451911608225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2660: u = 27811 + 2660*131072 = 348679331, B = 200839294738, arrivals 247/174. -/
theorem cell16_arrivals :
    iter 247 200839294738 = 1 ∧ iter 174 1807553652641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200839294738 ↔ P 1807553652641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200839294738 ≠ iter k 1807553652641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2660: u = 224419 + 2660*262144 = 697527459, B = 401775816466, arrivals 267/202. -/
theorem cell17_arrivals :
    iter 267 401775816466 = 1 ∧ iter 202 3615982348193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401775816466 ↔ P 3615982348193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 401775816466 ≠ iter k 3615982348193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2660: u = 93347 + 2660*524288 = 1394699427, B = 803346870034, arrivals 127/127. -/
theorem cell18_arrivals :
    iter 127 803346870034 = 1 ∧ iter 127 7230121830305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803346870034 ↔ P 7230121830305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 251613155. -/
theorem cell18_meet : iter 37 803346870034 = iter 37 7230121830305 := by
  decide +kernel
/-- Cell 28 at j = 2660: u = 409824419 + 2660*452984832 = 1205349477539, B = 694281299062546, arrivals 208/235. -/
theorem cell28_arrivals :
    iter 208 694281299062546 = 1 ∧ iter 235 6248531691562913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694281299062546 ↔ P 6248531691562913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 694281299062546 ≠ iter k 6248531691562913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2660: [0, 3, 4, 5, 6, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3064402 ≠ iter k 27579617 ∧
    iter k 24520978 ≠ iter k 220688801 ∧
    iter k 49040146 ≠ iter k 441361313 ∧
    iter k 98060050 ≠ iter k 882540449 ∧
    iter k 196173586 ≠ iter k 1765562273 ∧
    iter k 25104772882 ≠ iter k 225942955937 ∧
    iter k 50212400914 ≠ iter k 451911608225 ∧
    iter k 200839294738 ≠ iter k 1807553652641 ∧
    iter k 401775816466 ≠ iter k 3615982348193 ∧
    iter k 694281299062546 ≠ iter k 6248531691562913 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2660
