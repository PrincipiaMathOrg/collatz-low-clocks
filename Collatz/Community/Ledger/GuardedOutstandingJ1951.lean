set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1951.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1951, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1951 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1951.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1951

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










/-- Cell 0 at j = 1951: u = 0 + 1951*2 = 3902, B = 2247634, arrivals 53/164. -/
theorem cell0_arrivals :
    iter 53 2247634 = 1 ∧ iter 164 20228705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2247634 ↔ P 20228705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2247634 ≠ iter k 20228705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1951: u = 1 + 1951*4 = 7805, B = 4495762, arrivals 62/127. -/
theorem cell1_arrivals :
    iter 62 4495762 = 1 ∧ iter 127 40461857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4495762 ↔ P 40461857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4495762 ≠ iter k 40461857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1951: u = 7 + 1951*8 = 15615, B = 8994322, arrivals 82/139. -/
theorem cell2_arrivals :
    iter 82 8994322 = 1 ∧ iter 139 80948897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8994322 ↔ P 80948897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8994322 ≠ iter k 80948897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1951: u = 11 + 1951*16 = 31227, B = 17986834, arrivals 216/113. -/
theorem cell3_arrivals :
    iter 216 17986834 = 1 ∧ iter 113 161881505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17986834 ↔ P 161881505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17986834 ≠ iter k 161881505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1951: u = 19 + 1951*32 = 62451, B = 35971858, arrivals 79/130. -/
theorem cell4_arrivals :
    iter 79 35971858 = 1 ∧ iter 130 323746721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35971858 ↔ P 323746721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35971858 ≠ iter k 323746721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1951: u = 3 + 1951*64 = 124867, B = 71923474, arrivals 280/142. -/
theorem cell5_arrivals :
    iter 280 71923474 = 1 ∧ iter 142 647311265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71923474 ↔ P 647311265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 279, value 2. -/
theorem cell5_meet : iter 279 71923474 = iter 279 647311265 := by
  decide +kernel
/-- Cell 6 at j = 1951: u = 99 + 1951*128 = 249827, B = 143900434, arrivals 197/151. -/
theorem cell6_arrivals :
    iter 197 143900434 = 1 ∧ iter 151 1295103905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143900434 ↔ P 1295103905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 143900434 = iter 196 1295103905 := by
  decide +kernel
/-- Cell 7 at j = 1951: u = 35 + 1951*256 = 499491, B = 287706898, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 287706898 = 1 ∧ iter 144 2589362081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287706898 ↔ P 2589362081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 64807148. -/
theorem cell7_meet : iter 18 287706898 = iter 18 2589362081 := by
  decide +kernel
/-- Cell 8 at j = 1951: u = 419 + 1951*512 = 999331, B = 575614738, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 575614738 = 1 ∧ iter 145 5180532641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575614738 ↔ P 5180532641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 66, value 14456. -/
theorem cell8_meet : iter 66 575614738 = iter 66 5180532641 := by
  decide +kernel
/-- Cell 9 at j = 1951: u = 675 + 1951*1024 = 1998499, B = 1151135506, arrivals 84/116. -/
theorem cell9_arrivals :
    iter 84 1151135506 = 1 ∧ iter 116 10360219553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151135506 ↔ P 10360219553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 1151135506 = iter 115 10360219553 := by
  decide +kernel
/-- Cell 10 at j = 1951: u = 163 + 1951*2048 = 3995811, B = 2301587218, arrivals 101/147. -/
theorem cell10_arrivals :
    iter 101 2301587218 = 1 ∧ iter 147 20714284961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2301587218 ↔ P 20714284961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2301587218 = iter 146 20714284961 := by
  decide +kernel
/-- Cell 11 at j = 1951: u = 1187 + 1951*4096 = 7992483, B = 4603670290, arrivals 156/86. -/
theorem cell11_arrivals :
    iter 156 4603670290 = 1 ∧ iter 86 41433032609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4603670290 ↔ P 41433032609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4603670290 = iter 155 41433032609 := by
  decide +kernel
/-- Cell 12 at j = 1951: u = 7331 + 1951*8192 = 15989923, B = 9210195730, arrivals 103/157. -/
theorem cell12_arrivals :
    iter 103 9210195730 = 1 ∧ iter 157 82891761569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9210195730 ↔ P 82891761569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 9210195730 = iter 156 82891761569 := by
  decide +kernel
/-- Cell 13 at j = 1951: u = 3235 + 1951*16384 = 31968419, B = 18413809426, arrivals 120/123. -/
theorem cell13_arrivals :
    iter 120 18413809426 = 1 ∧ iter 123 165724284833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18413809426 ↔ P 165724284833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18413809426 ≠ iter k 165724284833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1951: u = 11427 + 1951*32768 = 63941795, B = 36830474002, arrivals 140/159. -/
theorem cell14_arrivals :
    iter 140 36830474002 = 1 ∧ iter 159 331474266017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36830474002 ↔ P 331474266017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36830474002 ≠ iter k 331474266017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1951: u = 27811 + 1951*131072 = 255749283, B = 147311587090, arrivals 199/172. -/
theorem cell16_arrivals :
    iter 199 147311587090 = 1 ∧ iter 172 1325804283809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147311587090 ↔ P 1325804283809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 147311587090 ≠ iter k 1325804283809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1951: u = 224419 + 1951*262144 = 511667363, B = 294720401170, arrivals 143/127. -/
theorem cell17_arrivals :
    iter 143 294720401170 = 1 ∧ iter 127 2652483610529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294720401170 ↔ P 2652483610529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 294720401170 = iter 142 2652483610529 := by
  decide +kernel
/-- Cell 18 at j = 1951: u = 93347 + 1951*524288 = 1022979235, B = 589236039442, arrivals 182/228. -/
theorem cell18_arrivals :
    iter 182 589236039442 = 1 ∧ iter 228 5303124354977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589236039442 ↔ P 5303124354977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 589236039442 = iter 227 5303124354977 := by
  decide +kernel
/-- Cell 28 at j = 1951: u = 409824419 + 1951*452984832 = 884183231651, B = 509289541431058, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 509289541431058 = 1 ∧ iter 225 4583605872879521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509289541431058 ↔ P 4583605872879521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 67294378091. -/
theorem cell28_meet : iter 43 509289541431058 = iter 43 4583605872879521 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1951: [0, 1, 2, 3, 4, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2247634 ≠ iter k 20228705 ∧
    iter k 4495762 ≠ iter k 40461857 ∧
    iter k 8994322 ≠ iter k 80948897 ∧
    iter k 17986834 ≠ iter k 161881505 ∧
    iter k 35971858 ≠ iter k 323746721 ∧
    iter k 18413809426 ≠ iter k 165724284833 ∧
    iter k 36830474002 ≠ iter k 331474266017 ∧
    iter k 147311587090 ≠ iter k 1325804283809 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1951
