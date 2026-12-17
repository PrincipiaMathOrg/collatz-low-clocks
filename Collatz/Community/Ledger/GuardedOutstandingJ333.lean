set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 333.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 333, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 333 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 333.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ333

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










/-- Cell 0 at j = 333: u = 0 + 333*2 = 666, B = 383698, arrivals 144/125. -/
theorem cell0_arrivals :
    iter 144 383698 = 1 ∧ iter 125 3453281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383698 ↔ P 3453281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 383698 ≠ iter k 3453281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 333: u = 1 + 333*4 = 1333, B = 767890, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 767890 = 1 ∧ iter 107 6911009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767890 ↔ P 6911009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 767890 = iter 106 6911009 := by
  decide +kernel
/-- Cell 2 at j = 333: u = 7 + 333*8 = 2671, B = 1538578, arrivals 70/70. -/
theorem cell2_arrivals :
    iter 70 1538578 = 1 ∧ iter 70 13847201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1538578 ↔ P 13847201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 47, value 344. -/
theorem cell2_meet : iter 47 1538578 = iter 47 13847201 := by
  decide +kernel
/-- Cell 3 at j = 333: u = 11 + 333*16 = 5339, B = 3075346, arrivals 147/212. -/
theorem cell3_arrivals :
    iter 147 3075346 = 1 ∧ iter 212 27678113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3075346 ↔ P 27678113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3075346 ≠ iter k 27678113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 333: u = 19 + 333*32 = 10675, B = 6148882, arrivals 167/75. -/
theorem cell4_arrivals :
    iter 167 6148882 = 1 ∧ iter 75 55339937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6148882 ↔ P 55339937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 6148882 = iter 166 55339937 := by
  decide +kernel
/-- Cell 5 at j = 333: u = 3 + 333*64 = 21315, B = 12277522, arrivals 149/76. -/
theorem cell5_arrivals :
    iter 149 12277522 = 1 ∧ iter 76 110497697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12277522 ↔ P 110497697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 12277522 ≠ iter k 110497697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 333: u = 99 + 333*128 = 42723, B = 24608530, arrivals 85/123. -/
theorem cell6_arrivals :
    iter 85 24608530 = 1 ∧ iter 123 221476769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24608530 ↔ P 221476769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 24608530 = iter 122 221476769 := by
  decide +kernel
/-- Cell 7 at j = 333: u = 35 + 333*256 = 85283, B = 49123090, arrivals 197/75. -/
theorem cell7_arrivals :
    iter 197 49123090 = 1 ∧ iter 75 442107809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49123090 ↔ P 442107809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 196, value 2. -/
theorem cell7_meet : iter 196 49123090 = iter 196 442107809 := by
  decide +kernel
/-- Cell 8 at j = 333: u = 419 + 333*512 = 170915, B = 98447122, arrivals 60/114. -/
theorem cell8_arrivals :
    iter 60 98447122 = 1 ∧ iter 114 886024097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98447122 ↔ P 886024097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 98447122 = iter 113 886024097 := by
  decide +kernel
/-- Cell 9 at j = 333: u = 675 + 333*1024 = 341667, B = 196800274, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 196800274 = 1 ∧ iter 134 1771202465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196800274 ↔ P 1771202465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 1829. -/
theorem cell9_meet : iter 50 196800274 = iter 50 1771202465 := by
  decide +kernel
/-- Cell 10 at j = 333: u = 163 + 333*2048 = 682147, B = 392916754, arrivals 146/192. -/
theorem cell10_arrivals :
    iter 146 392916754 = 1 ∧ iter 192 3536250785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392916754 ↔ P 3536250785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 392916754 = iter 191 3536250785 := by
  decide +kernel
/-- Cell 11 at j = 333: u = 1187 + 333*4096 = 1365155, B = 786329362, arrivals 174/212. -/
theorem cell11_arrivals :
    iter 174 786329362 = 1 ∧ iter 212 7076964257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786329362 ↔ P 7076964257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 786329362 = iter 211 7076964257 := by
  decide +kernel
/-- Cell 12 at j = 333: u = 7331 + 333*8192 = 2735267, B = 1575513874, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 1575513874 = 1 ∧ iter 186 14179624865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1575513874 ↔ P 14179624865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 91, value 456833. -/
theorem cell12_meet : iter 91 1575513874 = iter 91 14179624865 := by
  decide +kernel
/-- Cell 13 at j = 333: u = 3235 + 333*16384 = 5459107, B = 3144445714, arrivals 119/203. -/
theorem cell13_arrivals :
    iter 119 3144445714 = 1 ∧ iter 203 28300011425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3144445714 ↔ P 28300011425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 3144445714 = iter 202 28300011425 := by
  decide +kernel
/-- Cell 14 at j = 333: u = 11427 + 333*32768 = 10923171, B = 6291746578, arrivals 112/112. -/
theorem cell14_arrivals :
    iter 112 6291746578 = 1 ∧ iter 112 56625719201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6291746578 ↔ P 56625719201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 179572160. -/
theorem cell14_meet : iter 40 6291746578 = iter 40 56625719201 := by
  decide +kernel
/-- Cell 16 at j = 333: u = 27811 + 333*131072 = 43674787, B = 25156677394, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 25156677394 = 1 ∧ iter 141 226410096545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25156677394 ↔ P 226410096545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 2103500. -/
theorem cell16_meet : iter 50 25156677394 = iter 50 226410096545 := by
  decide +kernel
/-- Cell 17 at j = 333: u = 224419 + 333*262144 = 87518371, B = 50410581778, arrivals 199/142. -/
theorem cell17_arrivals :
    iter 199 50410581778 = 1 ∧ iter 142 453695236001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50410581778 ↔ P 453695236001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 50410581778 ≠ iter k 453695236001 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 333: u = 93347 + 333*524288 = 174681251, B = 100616400658, arrivals 124/170. -/
theorem cell18_arrivals :
    iter 124 100616400658 = 1 ∧ iter 170 905547605921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100616400658 ↔ P 905547605921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 100616400658 = iter 169 905547605921 := by
  decide +kernel
/-- Cell 28 at j = 333: u = 409824419 + 333*452984832 = 151253773475, B = 87122173521682, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 87122173521682 = 1 ∧ iter 197 784099561695137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87122173521682 ↔ P 784099561695137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 34186070. -/
theorem cell28_meet : iter 72 87122173521682 = iter 72 784099561695137 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 333: [0, 3, 5, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 383698 ≠ iter k 3453281 ∧
    iter k 3075346 ≠ iter k 27678113 ∧
    iter k 12277522 ≠ iter k 110497697 ∧
    iter k 50410581778 ≠ iter k 453695236001 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ333
