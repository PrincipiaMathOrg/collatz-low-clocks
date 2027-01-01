set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 194.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 194, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 194 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 194.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ194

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










/-- Cell 0 at j = 194: u = 0 + 194*2 = 388, B = 223570, arrivals 91/110. -/
theorem cell0_arrivals :
    iter 91 223570 = 1 ∧ iter 110 2012129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223570 ↔ P 2012129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 223570 ≠ iter k 2012129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 194: u = 1 + 194*4 = 777, B = 447634, arrivals 65/46. -/
theorem cell1_arrivals :
    iter 65 447634 = 1 ∧ iter 46 4028705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447634 ↔ P 4028705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 447634 ≠ iter k 4028705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 194: u = 7 + 194*8 = 1559, B = 898066, arrivals 123/169. -/
theorem cell2_arrivals :
    iter 123 898066 = 1 ∧ iter 169 8082593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898066 ↔ P 8082593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 898066 = iter 168 8082593 := by
  decide +kernel
/-- Cell 3 at j = 194: u = 11 + 194*16 = 3115, B = 1794322, arrivals 67/67. -/
theorem cell3_arrivals :
    iter 67 1794322 = 1 ∧ iter 67 16148897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1794322 ↔ P 16148897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 227351. -/
theorem cell3_meet : iter 22 1794322 = iter 22 16148897 := by
  decide +kernel
/-- Cell 4 at j = 194: u = 19 + 194*32 = 6227, B = 3586834, arrivals 87/152. -/
theorem cell4_arrivals :
    iter 87 3586834 = 1 ∧ iter 152 32281505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3586834 ↔ P 32281505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3586834 ≠ iter k 32281505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 194: u = 3 + 194*64 = 12419, B = 7153426, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 7153426 = 1 ∧ iter 96 64380833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7153426 ↔ P 64380833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 127460. -/
theorem cell5_meet : iter 28 7153426 = iter 28 64380833 := by
  decide +kernel
/-- Cell 6 at j = 194: u = 99 + 194*128 = 24931, B = 14360338, arrivals 70/135. -/
theorem cell6_arrivals :
    iter 70 14360338 = 1 ∧ iter 135 129243041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14360338 ↔ P 129243041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 14360338 ≠ iter k 129243041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 194: u = 35 + 194*256 = 49699, B = 28626706, arrivals 101/71. -/
theorem cell7_arrivals :
    iter 101 28626706 = 1 ∧ iter 71 257640353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28626706 ↔ P 257640353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 100, value 2. -/
theorem cell7_meet : iter 100 28626706 = iter 100 257640353 := by
  decide +kernel
/-- Cell 8 at j = 194: u = 419 + 194*512 = 99747, B = 57454354, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 57454354 = 1 ∧ iter 156 517089185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57454354 ↔ P 517089185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 290. -/
theorem cell8_meet : iter 81 57454354 = iter 81 517089185 := by
  decide +kernel
/-- Cell 9 at j = 194: u = 675 + 194*1024 = 199331, B = 114814738, arrivals 100/176. -/
theorem cell9_arrivals :
    iter 100 114814738 = 1 ∧ iter 176 1033332641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114814738 ↔ P 1033332641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 114814738 = iter 175 1033332641 := by
  decide +kernel
/-- Cell 10 at j = 194: u = 163 + 194*2048 = 397475, B = 228945682, arrivals 177/177. -/
theorem cell10_arrivals :
    iter 177 228945682 = 1 ∧ iter 177 2060511137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228945682 ↔ P 2060511137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 3071. -/
theorem cell10_meet : iter 78 228945682 = iter 78 2060511137 := by
  decide +kernel
/-- Cell 11 at j = 194: u = 1187 + 194*4096 = 795811, B = 458387218, arrivals 78/243. -/
theorem cell11_arrivals :
    iter 78 458387218 = 1 ∧ iter 243 4125484961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458387218 ↔ P 4125484961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 458387218 ≠ iter k 4125484961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 194: u = 7331 + 194*8192 = 1596579, B = 919629586, arrivals 106/76. -/
theorem cell12_arrivals :
    iter 106 919629586 = 1 ∧ iter 76 8276666273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919629586 ↔ P 8276666273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 105, value 2. -/
theorem cell12_meet : iter 105 919629586 = iter 105 8276666273 := by
  decide +kernel
/-- Cell 13 at j = 194: u = 3235 + 194*16384 = 3181731, B = 1832677138, arrivals 180/153. -/
theorem cell13_arrivals :
    iter 180 1832677138 = 1 ∧ iter 153 16494094241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1832677138 ↔ P 16494094241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1832677138 ≠ iter k 16494094241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 194: u = 11427 + 194*32768 = 6368419, B = 3668209426, arrivals 135/116. -/
theorem cell14_arrivals :
    iter 135 3668209426 = 1 ∧ iter 116 33013884833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3668209426 ↔ P 33013884833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3668209426 ≠ iter k 33013884833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 194: u = 27811 + 194*131072 = 25455779, B = 14662528786, arrivals 183/118. -/
theorem cell16_arrivals :
    iter 183 14662528786 = 1 ∧ iter 118 131962759073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14662528786 ↔ P 131962759073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 14662528786 ≠ iter k 131962759073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 194: u = 224419 + 194*262144 = 51080355, B = 29422284562, arrivals 108/160. -/
theorem cell17_arrivals :
    iter 108 29422284562 = 1 ∧ iter 160 264800561057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29422284562 ↔ P 264800561057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 159, value 2. -/
theorem cell17_meet : iter 159 29422284562 = iter 159 264800561057 := by
  decide +kernel
/-- Cell 18 at j = 194: u = 93347 + 194*524288 = 101805219, B = 58639806226, arrivals 193/185. -/
theorem cell18_arrivals :
    iter 193 58639806226 = 1 ∧ iter 185 527758256033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58639806226 ↔ P 527758256033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 58639806226 = iter 192 527758256033 := by
  decide +kernel
/-- Cell 28 at j = 194: u = 409824419 + 194*452984832 = 88288881827, B = 50854395932434, arrivals 282/250. -/
theorem cell28_arrivals :
    iter 282 50854395932434 = 1 ∧ iter 250 457689563391905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50854395932434 ↔ P 457689563391905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 281, value 2. -/
theorem cell28_meet : iter 281 50854395932434 = iter 281 457689563391905 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 194: [0, 1, 4, 6, 11, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 223570 ≠ iter k 2012129 ∧
    iter k 447634 ≠ iter k 4028705 ∧
    iter k 3586834 ≠ iter k 32281505 ∧
    iter k 14360338 ≠ iter k 129243041 ∧
    iter k 458387218 ≠ iter k 4125484961 ∧
    iter k 1832677138 ≠ iter k 16494094241 ∧
    iter k 3668209426 ≠ iter k 33013884833 ∧
    iter k 14662528786 ≠ iter k 131962759073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ194
