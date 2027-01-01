set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1022.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1022, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1022 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1022.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1022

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










/-- Cell 0 at j = 1022: u = 0 + 1022*2 = 2044, B = 1177426, arrivals 144/87. -/
theorem cell0_arrivals :
    iter 144 1177426 = 1 ∧ iter 87 10596833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177426 ↔ P 10596833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1177426 ≠ iter k 10596833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1022: u = 1 + 1022*4 = 4089, B = 2355346, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 2355346 = 1 ∧ iter 99 21198113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2355346 ↔ P 21198113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 83936. -/
theorem cell1_meet : iter 27 2355346 = iter 27 21198113 := by
  decide +kernel
/-- Cell 2 at j = 1022: u = 7 + 1022*8 = 8183, B = 4713490, arrivals 89/116. -/
theorem cell2_arrivals :
    iter 89 4713490 = 1 ∧ iter 116 42421409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4713490 ↔ P 42421409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4713490 ≠ iter k 42421409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1022: u = 11 + 1022*16 = 16363, B = 9425170, arrivals 90/90. -/
theorem cell3_arrivals :
    iter 90 9425170 = 1 ∧ iter 90 84826529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9425170 ↔ P 84826529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 7094. -/
theorem cell3_meet : iter 50 9425170 = iter 50 84826529 := by
  decide +kernel
/-- Cell 4 at j = 1022: u = 19 + 1022*32 = 32723, B = 18848530, arrivals 118/110. -/
theorem cell4_arrivals :
    iter 118 18848530 = 1 ∧ iter 110 169636769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18848530 ↔ P 169636769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 18848530 = iter 117 169636769 := by
  decide +kernel
/-- Cell 5 at j = 1022: u = 3 + 1022*64 = 65411, B = 37676818, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 37676818 = 1 ∧ iter 149 339091361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37676818 ↔ P 339091361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 134417. -/
theorem cell5_meet : iter 43 37676818 = iter 43 339091361 := by
  decide +kernel
/-- Cell 6 at j = 1022: u = 99 + 1022*128 = 130915, B = 75407122, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 75407122 = 1 ∧ iter 96 678664097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75407122 ↔ P 678664097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 3023102. -/
theorem cell6_meet : iter 30 75407122 = iter 30 678664097 := by
  decide +kernel
/-- Cell 7 at j = 1022: u = 35 + 1022*256 = 261667, B = 150720274, arrivals 124/105. -/
theorem cell7_arrivals :
    iter 124 150720274 = 1 ∧ iter 105 1356482465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150720274 ↔ P 1356482465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 150720274 ≠ iter k 1356482465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1022: u = 419 + 1022*512 = 523683, B = 301641490, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 301641490 = 1 ∧ iter 171 2714773409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301641490 ↔ P 2714773409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 33972986. -/
theorem cell8_meet : iter 19 301641490 = iter 19 2714773409 := by
  decide +kernel
/-- Cell 9 at j = 1022: u = 675 + 1022*1024 = 1047203, B = 603189010, arrivals 123/172. -/
theorem cell9_arrivals :
    iter 123 603189010 = 1 ∧ iter 172 5428701089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603189010 ↔ P 5428701089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 603189010 ≠ iter k 5428701089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1022: u = 163 + 1022*2048 = 2093219, B = 1205694226, arrivals 78/135. -/
theorem cell10_arrivals :
    iter 78 1205694226 = 1 ∧ iter 135 10851248033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205694226 ↔ P 10851248033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1205694226 ≠ iter k 10851248033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1022: u = 1187 + 1022*4096 = 4187299, B = 2411884306, arrivals 98/79. -/
theorem cell11_arrivals :
    iter 98 2411884306 = 1 ∧ iter 79 21706958753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2411884306 ↔ P 21706958753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2411884306 ≠ iter k 21706958753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1022: u = 7331 + 1022*8192 = 8379555, B = 4826623762, arrivals 202/202. -/
theorem cell12_arrivals :
    iter 202 4826623762 = 1 ∧ iter 202 43439613857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4826623762 ↔ P 43439613857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 89, value 69113. -/
theorem cell12_meet : iter 89 4826623762 = iter 89 43439613857 := by
  decide +kernel
/-- Cell 13 at j = 1022: u = 3235 + 1022*16384 = 16747683, B = 9646665490, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 9646665490 = 1 ∧ iter 176 86819989409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9646665490 ↔ P 86819989409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 181694. -/
theorem cell13_meet : iter 68 9646665490 = iter 68 86819989409 := by
  decide +kernel
/-- Cell 14 at j = 1022: u = 11427 + 1022*32768 = 33500323, B = 19296186130, arrivals 166/101. -/
theorem cell14_arrivals :
    iter 166 19296186130 = 1 ∧ iter 101 173665675169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19296186130 ↔ P 173665675169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19296186130 ≠ iter k 173665675169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1022: u = 27811 + 1022*131072 = 133983395, B = 77174435602, arrivals 179/187. -/
theorem cell16_arrivals :
    iter 179 77174435602 = 1 ∧ iter 187 694569920417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77174435602 ↔ P 694569920417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 77174435602 = iter 186 694569920417 := by
  decide +kernel
/-- Cell 17 at j = 1022: u = 224419 + 1022*262144 = 268135587, B = 154446098194, arrivals 104/291. -/
theorem cell17_arrivals :
    iter 104 154446098194 = 1 ∧ iter 291 1390014883745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154446098194 ↔ P 1390014883745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 154446098194 ≠ iter k 1390014883745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1022: u = 93347 + 1022*524288 = 535915683, B = 308687433490, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 308687433490 = 1 ∧ iter 181 2778186901409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308687433490 ↔ P 2778186901409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 118, value 1460. -/
theorem cell18_meet : iter 118 308687433490 = iter 118 2778186901409 := by
  decide +kernel
/-- Cell 28 at j = 1022: u = 409824419 + 1022*452984832 = 463360322723, B = 266895545888530, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 266895545888530 = 1 ∧ iter 251 2402059912996769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266895545888530 ↔ P 2402059912996769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 138, value 71012. -/
theorem cell28_meet : iter 138 266895545888530 = iter 138 2402059912996769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1022: [0, 2, 7, 9, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1177426 ≠ iter k 10596833 ∧
    iter k 4713490 ≠ iter k 42421409 ∧
    iter k 150720274 ≠ iter k 1356482465 ∧
    iter k 603189010 ≠ iter k 5428701089 ∧
    iter k 1205694226 ≠ iter k 10851248033 ∧
    iter k 2411884306 ≠ iter k 21706958753 ∧
    iter k 19296186130 ≠ iter k 173665675169 ∧
    iter k 154446098194 ≠ iter k 1390014883745 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1022
