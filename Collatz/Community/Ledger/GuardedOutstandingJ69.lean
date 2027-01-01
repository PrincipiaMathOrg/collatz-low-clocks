set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 69.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 69, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 69 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 69.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ69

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










/-- Cell 0 at j = 69: u = 0 + 69*2 = 138, B = 79570, arrivals 80/53. -/
theorem cell0_arrivals :
    iter 80 79570 = 1 ∧ iter 53 716129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79570 ↔ P 716129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 79570 ≠ iter k 716129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 69: u = 1 + 69*4 = 277, B = 159634, arrivals 73/111. -/
theorem cell1_arrivals :
    iter 73 159634 = 1 ∧ iter 111 1436705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159634 ↔ P 1436705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 159634 = iter 110 1436705 := by
  decide +kernel
/-- Cell 2 at j = 69: u = 7 + 69*8 = 559, B = 322066, arrivals 82/139. -/
theorem cell2_arrivals :
    iter 82 322066 = 1 ∧ iter 139 2898593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322066 ↔ P 2898593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 322066 ≠ iter k 2898593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 69: u = 11 + 69*16 = 1115, B = 642322, arrivals 86/140. -/
theorem cell3_arrivals :
    iter 86 642322 = 1 ∧ iter 140 5780897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642322 ↔ P 5780897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 642322 = iter 139 5780897 := by
  decide +kernel
/-- Cell 4 at j = 69: u = 19 + 69*32 = 2227, B = 1282834, arrivals 141/152. -/
theorem cell4_arrivals :
    iter 141 1282834 = 1 ∧ iter 152 11545505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1282834 ↔ P 11545505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1282834 ≠ iter k 11545505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 69: u = 3 + 69*64 = 4419, B = 2545426, arrivals 107/72. -/
theorem cell5_arrivals :
    iter 107 2545426 = 1 ∧ iter 72 22908833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2545426 ↔ P 22908833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2545426 ≠ iter k 22908833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 69: u = 99 + 69*128 = 8931, B = 5144338, arrivals 143/170. -/
theorem cell6_arrivals :
    iter 143 5144338 = 1 ∧ iter 170 46299041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5144338 ↔ P 46299041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 5144338 ≠ iter k 46299041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 69: u = 35 + 69*256 = 17699, B = 10194706, arrivals 98/125. -/
theorem cell7_arrivals :
    iter 98 10194706 = 1 ∧ iter 125 91752353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10194706 ↔ P 91752353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 10194706 ≠ iter k 91752353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 69: u = 419 + 69*512 = 35747, B = 20590354, arrivals 80/156. -/
theorem cell8_arrivals :
    iter 80 20590354 = 1 ∧ iter 156 185313185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20590354 ↔ P 185313185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 20590354 = iter 155 185313185 := by
  decide +kernel
/-- Cell 9 at j = 69: u = 675 + 69*1024 = 71331, B = 41086738, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 41086738 = 1 ∧ iter 146 369780641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41086738 ↔ P 369780641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 28955. -/
theorem cell9_meet : iter 39 41086738 = iter 39 369780641 := by
  decide +kernel
/-- Cell 10 at j = 69: u = 163 + 69*2048 = 141475, B = 81489682, arrivals 109/212. -/
theorem cell10_arrivals :
    iter 109 81489682 = 1 ∧ iter 212 733407137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81489682 ↔ P 733407137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 81489682 ≠ iter k 733407137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 69: u = 1187 + 69*4096 = 283811, B = 163475218, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 163475218 = 1 ∧ iter 91 1471276961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163475218 ↔ P 1471276961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 691220. -/
theorem cell11_meet : iter 38 163475218 = iter 38 1471276961 := by
  decide +kernel
/-- Cell 12 at j = 69: u = 7331 + 69*8192 = 572579, B = 329805586, arrivals 149/233. -/
theorem cell12_arrivals :
    iter 149 329805586 = 1 ∧ iter 233 2968250273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329805586 ↔ P 2968250273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 329805586 = iter 232 2968250273 := by
  decide +kernel
/-- Cell 13 at j = 69: u = 3235 + 69*16384 = 1133731, B = 653029138, arrivals 131/131. -/
theorem cell13_arrivals :
    iter 131 653029138 = 1 ∧ iter 131 5877262241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653029138 ↔ P 5877262241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 88661. -/
theorem cell13_meet : iter 81 653029138 = iter 81 5877262241 := by
  decide +kernel
/-- Cell 14 at j = 69: u = 11427 + 69*32768 = 2272419, B = 1308913426, arrivals 97/151. -/
theorem cell14_arrivals :
    iter 97 1308913426 = 1 ∧ iter 151 11780220833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1308913426 ↔ P 11780220833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 1308913426 = iter 150 11780220833 := by
  decide +kernel
/-- Cell 16 at j = 69: u = 27811 + 69*131072 = 9071779, B = 5225344786, arrivals 172/218. -/
theorem cell16_arrivals :
    iter 172 5225344786 = 1 ∧ iter 218 47028103073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5225344786 ↔ P 47028103073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 5225344786 = iter 217 47028103073 := by
  decide +kernel
/-- Cell 17 at j = 69: u = 224419 + 69*262144 = 18312355, B = 10547916562, arrivals 154/165. -/
theorem cell17_arrivals :
    iter 154 10547916562 = 1 ∧ iter 165 94931249057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10547916562 ↔ P 94931249057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 10547916562 ≠ iter k 94931249057 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 69: u = 93347 + 69*524288 = 36269219, B = 20891070226, arrivals 136/155. -/
theorem cell18_arrivals :
    iter 136 20891070226 = 1 ∧ iter 155 188019632033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20891070226 ↔ P 188019632033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 20891070226 ≠ iter k 188019632033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 69: u = 409824419 + 69*452984832 = 31665777827, B = 18239488028434, arrivals 252/309. -/
theorem cell28_arrivals :
    iter 252 18239488028434 = 1 ∧ iter 309 164155392255905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18239488028434 ↔ P 164155392255905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 18239488028434 ≠ iter k 164155392255905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 69: [0, 2, 4, 5, 6, 7, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 79570 ≠ iter k 716129 ∧
    iter k 322066 ≠ iter k 2898593 ∧
    iter k 1282834 ≠ iter k 11545505 ∧
    iter k 2545426 ≠ iter k 22908833 ∧
    iter k 5144338 ≠ iter k 46299041 ∧
    iter k 10194706 ≠ iter k 91752353 ∧
    iter k 81489682 ≠ iter k 733407137 ∧
    iter k 10547916562 ≠ iter k 94931249057 ∧
    iter k 20891070226 ≠ iter k 188019632033 ∧
    iter k 18239488028434 ≠ iter k 164155392255905 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ69
