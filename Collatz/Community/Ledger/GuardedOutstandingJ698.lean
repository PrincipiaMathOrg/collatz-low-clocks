set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 698.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 698, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 698 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 698.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ698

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










/-- Cell 0 at j = 698: u = 0 + 698*2 = 1396, B = 804178, arrivals 153/134. -/
theorem cell0_arrivals :
    iter 153 804178 = 1 ∧ iter 134 7237601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804178 ↔ P 7237601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 804178 ≠ iter k 7237601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 698: u = 1 + 698*4 = 2793, B = 1608850, arrivals 97/97. -/
theorem cell1_arrivals :
    iter 97 1608850 = 1 ∧ iter 97 14479649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1608850 ↔ P 14479649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 28667. -/
theorem cell1_meet : iter 28 1608850 = iter 28 14479649 := by
  decide +kernel
/-- Cell 2 at j = 698: u = 7 + 698*8 = 5591, B = 3220498, arrivals 109/136. -/
theorem cell2_arrivals :
    iter 109 3220498 = 1 ∧ iter 136 28984481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3220498 ↔ P 28984481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3220498 ≠ iter k 28984481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 698: u = 11 + 698*16 = 11179, B = 6439186, arrivals 148/91. -/
theorem cell3_arrivals :
    iter 148 6439186 = 1 ∧ iter 91 57952673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6439186 ↔ P 57952673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6439186 ≠ iter k 57952673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 698: u = 19 + 698*32 = 22355, B = 12876562, arrivals 111/100. -/
theorem cell4_arrivals :
    iter 111 12876562 = 1 ∧ iter 100 115889057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12876562 ↔ P 115889057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12876562 ≠ iter k 115889057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 698: u = 3 + 698*64 = 44675, B = 25732882, arrivals 74/261. -/
theorem cell5_arrivals :
    iter 74 25732882 = 1 ∧ iter 261 231595937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25732882 ↔ P 231595937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25732882 ≠ iter k 231595937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 698: u = 99 + 698*128 = 89443, B = 51519250, arrivals 178/86. -/
theorem cell6_arrivals :
    iter 178 51519250 = 1 ∧ iter 86 463673249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51519250 ↔ P 463673249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 51519250 = iter 177 463673249 := by
  decide +kernel
/-- Cell 7 at j = 698: u = 35 + 698*256 = 178723, B = 102944530, arrivals 141/103. -/
theorem cell7_arrivals :
    iter 141 102944530 = 1 ∧ iter 103 926500769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102944530 ↔ P 926500769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 140, value 2. -/
theorem cell7_meet : iter 140 102944530 = iter 140 926500769 := by
  decide +kernel
/-- Cell 8 at j = 698: u = 419 + 698*512 = 357795, B = 206090002, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 206090002 = 1 ∧ iter 104 1854810017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206090002 ↔ P 1854810017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 1570304. -/
theorem cell8_meet : iter 53 206090002 = iter 53 1854810017 := by
  decide +kernel
/-- Cell 9 at j = 698: u = 675 + 698*1024 = 715427, B = 412086034, arrivals 154/108. -/
theorem cell9_arrivals :
    iter 154 412086034 = 1 ∧ iter 108 3708774305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412086034 ↔ P 3708774305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 412086034 = iter 153 3708774305 := by
  decide +kernel
/-- Cell 10 at j = 698: u = 163 + 698*2048 = 1429667, B = 823488274, arrivals 182/163. -/
theorem cell10_arrivals :
    iter 182 823488274 = 1 ∧ iter 163 7411394465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823488274 ↔ P 7411394465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 823488274 ≠ iter k 7411394465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 698: u = 1187 + 698*4096 = 2860195, B = 1647472402, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 1647472402 = 1 ∧ iter 126 14827251617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1647472402 ↔ P 14827251617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 19569719. -/
theorem cell11_meet : iter 27 1647472402 = iter 27 14827251617 := by
  decide +kernel
/-- Cell 12 at j = 698: u = 7331 + 698*8192 = 5725347, B = 3297799954, arrivals 165/165. -/
theorem cell12_arrivals :
    iter 165 3297799954 = 1 ∧ iter 165 29680199585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3297799954 ↔ P 29680199585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 653627. -/
theorem cell12_meet : iter 44 3297799954 = iter 44 29680199585 := by
  decide +kernel
/-- Cell 13 at j = 698: u = 3235 + 698*16384 = 11439267, B = 6589017874, arrivals 77/158. -/
theorem cell13_arrivals :
    iter 77 6589017874 = 1 ∧ iter 158 59301160865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6589017874 ↔ P 59301160865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6589017874 ≠ iter k 59301160865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 698: u = 11427 + 698*32768 = 22883491, B = 13180890898, arrivals 129/224. -/
theorem cell14_arrivals :
    iter 129 13180890898 = 1 ∧ iter 224 118628018081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13180890898 ↔ P 118628018081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13180890898 ≠ iter k 118628018081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 698: u = 27811 + 698*131072 = 91516067, B = 52713254674, arrivals 169/180. -/
theorem cell16_arrivals :
    iter 169 52713254674 = 1 ∧ iter 180 474419292065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52713254674 ↔ P 474419292065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 52713254674 ≠ iter k 474419292065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 698: u = 224419 + 698*262144 = 183200931, B = 105523736338, arrivals 113/227. -/
theorem cell17_arrivals :
    iter 113 105523736338 = 1 ∧ iter 227 949713627041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105523736338 ↔ P 949713627041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 105523736338 = iter 226 949713627041 := by
  decide +kernel
/-- Cell 18 at j = 698: u = 93347 + 698*524288 = 366046371, B = 210842709778, arrivals 171/263. -/
theorem cell18_arrivals :
    iter 171 210842709778 = 1 ∧ iter 263 1897584388001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210842709778 ↔ P 1897584388001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 210842709778 = iter 262 1897584388001 := by
  decide +kernel
/-- Cell 28 at j = 698: u = 409824419 + 698*452984832 = 316593237155, B = 182357704601362, arrivals 122/157. -/
theorem cell28_arrivals :
    iter 122 182357704601362 = 1 ∧ iter 157 1641219341412257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182357704601362 ↔ P 1641219341412257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 182357704601362 ≠ iter k 1641219341412257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 698: [0, 2, 3, 4, 5, 10, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 804178 ≠ iter k 7237601 ∧
    iter k 3220498 ≠ iter k 28984481 ∧
    iter k 6439186 ≠ iter k 57952673 ∧
    iter k 12876562 ≠ iter k 115889057 ∧
    iter k 25732882 ≠ iter k 231595937 ∧
    iter k 823488274 ≠ iter k 7411394465 ∧
    iter k 6589017874 ≠ iter k 59301160865 ∧
    iter k 13180890898 ≠ iter k 118628018081 ∧
    iter k 52713254674 ≠ iter k 474419292065 ∧
    iter k 182357704601362 ≠ iter k 1641219341412257 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ698
