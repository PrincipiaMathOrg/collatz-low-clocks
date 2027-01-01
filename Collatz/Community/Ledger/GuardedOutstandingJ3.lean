set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3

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



/-- Cell 0 at j = 3: u = 0 + 3*2 = 6, B = 3538, arrivals 39/69. -/
theorem cell0_arrivals :
    iter 39 3538 = 1 ∧ iter 69 31841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3538 ↔ P 31841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 68, value 2. -/
theorem cell0_meet : iter 68 3538 = iter 68 31841 := by
  decide +kernel
/-- Cell 1 at j = 3: u = 1 + 3*4 = 13, B = 7570, arrivals 86/56. -/
theorem cell1_arrivals :
    iter 86 7570 = 1 ∧ iter 56 68129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7570 ↔ P 68129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 7570 = iter 85 68129 := by
  decide +kernel
/-- Cell 2 at j = 3: u = 7 + 3*8 = 31, B = 17938, arrivals 38/111. -/
theorem cell2_arrivals :
    iter 38 17938 = 1 ∧ iter 111 161441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17938 ↔ P 161441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17938 ≠ iter k 161441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3: u = 11 + 3*16 = 59, B = 34066, arrivals 104/58. -/
theorem cell3_arrivals :
    iter 104 34066 = 1 ∧ iter 58 306593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34066 ↔ P 306593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2. -/
theorem cell3_meet : iter 103 34066 = iter 103 306593 := by
  decide +kernel
/-- Cell 4 at j = 3: u = 19 + 3*32 = 115, B = 66322, arrivals 48/70. -/
theorem cell4_arrivals :
    iter 48 66322 = 1 ∧ iter 70 596897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66322 ↔ P 596897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 2. -/
theorem cell4_meet : iter 69 66322 = iter 69 596897 := by
  decide +kernel
/-- Cell 5 at j = 3: u = 3 + 3*64 = 195, B = 112402, arrivals 128/74. -/
theorem cell5_arrivals :
    iter 128 112402 = 1 ∧ iter 74 1011617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112402 ↔ P 1011617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 112402 = iter 127 1011617 := by
  decide +kernel
/-- Cell 6 at j = 3: u = 99 + 3*128 = 483, B = 278290, arrivals 61/180. -/
theorem cell6_arrivals :
    iter 61 278290 = 1 ∧ iter 180 2504609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278290 ↔ P 2504609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278290 ≠ iter k 2504609 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3: u = 35 + 3*256 = 803, B = 462610, arrivals 130/73. -/
theorem cell7_arrivals :
    iter 130 462610 = 1 ∧ iter 73 4163489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462610 ↔ P 4163489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 462610 ≠ iter k 4163489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3: u = 419 + 3*512 = 1955, B = 1126162, arrivals 90/74. -/
theorem cell8_arrivals :
    iter 90 1126162 = 1 ∧ iter 74 10135457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126162 ↔ P 10135457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 89, value 2. -/
theorem cell8_meet : iter 89 1126162 = iter 89 10135457 := by
  decide +kernel
/-- Cell 9 at j = 3: u = 675 + 3*1024 = 3747, B = 2158354, arrivals 72/110. -/
theorem cell9_arrivals :
    iter 72 2158354 = 1 ∧ iter 110 19425185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2158354 ↔ P 19425185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 109, value 2. -/
theorem cell9_meet : iter 109 2158354 = iter 109 19425185 := by
  decide +kernel
/-- Cell 10 at j = 3: u = 163 + 3*2048 = 6307, B = 3632914, arrivals 133/152. -/
theorem cell10_arrivals :
    iter 133 3632914 = 1 ∧ iter 152 32696225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3632914 ↔ P 32696225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3632914 ≠ iter k 32696225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3: u = 1187 + 3*4096 = 13475, B = 7761682, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 7761682 = 1 ∧ iter 104 69855137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7761682 ↔ P 69855137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 2774. -/
theorem cell11_meet : iter 59 7761682 = iter 59 69855137 := by
  decide +kernel
/-- Cell 12 at j = 3: u = 7331 + 3*8192 = 31907, B = 18378514, arrivals 75/110. -/
theorem cell12_arrivals :
    iter 75 18378514 = 1 ∧ iter 110 165406625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18378514 ↔ P 165406625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18378514 ≠ iter k 165406625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3: u = 3235 + 3*16384 = 52387, B = 30174994, arrivals 136/109. -/
theorem cell13_arrivals :
    iter 136 30174994 = 1 ∧ iter 109 271574945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30174994 ↔ P 271574945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30174994 ≠ iter k 271574945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3: u = 11427 + 3*32768 = 109731, B = 63205138, arrivals 102/134. -/
theorem cell14_arrivals :
    iter 102 63205138 = 1 ∧ iter 134 568846241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63205138 ↔ P 568846241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 63205138 = iter 133 568846241 := by
  decide +kernel
/-- Cell 16 at j = 3: u = 27811 + 3*131072 = 421027, B = 242511634, arrivals 93/93. -/
theorem cell16_arrivals :
    iter 93 242511634 = 1 ∧ iter 93 2182604705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242511634 ↔ P 2182604705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 151913. -/
theorem cell16_meet : iter 36 242511634 = iter 36 2182604705 := by
  decide +kernel
/-- Cell 17 at j = 3: u = 224419 + 3*262144 = 1010851, B = 582250258, arrivals 80/191. -/
theorem cell17_arrivals :
    iter 80 582250258 = 1 ∧ iter 191 5240252321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582250258 ↔ P 5240252321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 582250258 ≠ iter k 5240252321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3: u = 93347 + 3*524288 = 1666211, B = 959737618, arrivals 114/214. -/
theorem cell18_arrivals :
    iter 114 959737618 = 1 ∧ iter 214 8637638561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959737618 ↔ P 8637638561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 959737618 = iter 213 8637638561 := by
  decide +kernel
/-- Cell 28 at j = 3: u = 409824419 + 3*452984832 = 1768778915, B = 1018816655122, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 1018816655122 = 1 ∧ iter 167 9169349896097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018816655122 ↔ P 9169349896097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 120, value 3611. -/
theorem cell28_meet : iter 120 1018816655122 = iter 120 9169349896097 := by
  decide +kernel
/-- The seven opposite-parity cells at j = 3: [2, 6, 7, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17938 ≠ iter k 161441 ∧
    iter k 278290 ≠ iter k 2504609 ∧
    iter k 462610 ≠ iter k 4163489 ∧
    iter k 3632914 ≠ iter k 32696225 ∧
    iter k 18378514 ≠ iter k 165406625 ∧
    iter k 30174994 ≠ iter k 271574945 ∧
    iter k 582250258 ≠ iter k 5240252321 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3
