set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 75.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 75, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 75 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 75.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ75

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










/-- Cell 0 at j = 75: u = 0 + 75*2 = 150, B = 86482, arrivals 53/126. -/
theorem cell0_arrivals :
    iter 53 86482 = 1 ∧ iter 126 778337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86482 ↔ P 778337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 86482 ≠ iter k 778337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 75: u = 1 + 75*4 = 301, B = 173458, arrivals 54/89. -/
theorem cell1_arrivals :
    iter 54 173458 = 1 ∧ iter 89 1561121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173458 ↔ P 1561121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 173458 ≠ iter k 1561121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 75: u = 7 + 75*8 = 607, B = 349714, arrivals 174/71. -/
theorem cell2_arrivals :
    iter 174 349714 = 1 ∧ iter 71 3147425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349714 ↔ P 3147425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 349714 ≠ iter k 3147425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 75: u = 11 + 75*16 = 1211, B = 697618, arrivals 72/94. -/
theorem cell3_arrivals :
    iter 72 697618 = 1 ∧ iter 94 6278561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697618 ↔ P 6278561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 93, value 2. -/
theorem cell3_meet : iter 93 697618 = iter 93 6278561 := by
  decide +kernel
/-- Cell 4 at j = 75: u = 19 + 75*32 = 2419, B = 1393426, arrivals 92/130. -/
theorem cell4_arrivals :
    iter 92 1393426 = 1 ∧ iter 130 12540833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1393426 ↔ P 12540833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 1393426 = iter 129 12540833 := by
  decide +kernel
/-- Cell 5 at j = 75: u = 3 + 75*64 = 4803, B = 2766610, arrivals 169/93. -/
theorem cell5_arrivals :
    iter 169 2766610 = 1 ∧ iter 93 24899489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2766610 ↔ P 24899489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 2766610 = iter 168 24899489 := by
  decide +kernel
/-- Cell 6 at j = 75: u = 99 + 75*128 = 9699, B = 5586706, arrivals 151/121. -/
theorem cell6_arrivals :
    iter 151 5586706 = 1 ∧ iter 121 50280353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5586706 ↔ P 50280353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 5586706 = iter 150 50280353 := by
  decide +kernel
/-- Cell 7 at j = 75: u = 35 + 75*256 = 19235, B = 11079442, arrivals 95/60. -/
theorem cell7_arrivals :
    iter 95 11079442 = 1 ∧ iter 60 99714977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11079442 ↔ P 99714977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 11079442 ≠ iter k 99714977 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 75: u = 419 + 75*512 = 38819, B = 22359826, arrivals 96/123. -/
theorem cell8_arrivals :
    iter 96 22359826 = 1 ∧ iter 123 201238433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22359826 ↔ P 201238433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 22359826 ≠ iter k 201238433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 75: u = 675 + 75*1024 = 77475, B = 44625682, arrivals 97/108. -/
theorem cell9_arrivals :
    iter 97 44625682 = 1 ∧ iter 108 401631137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44625682 ↔ P 401631137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 44625682 ≠ iter k 401631137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 75: u = 163 + 75*2048 = 153763, B = 88567570, arrivals 90/155. -/
theorem cell10_arrivals :
    iter 90 88567570 = 1 ∧ iter 155 797108129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88567570 ↔ P 797108129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 88567570 ≠ iter k 797108129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 75: u = 1187 + 75*4096 = 308387, B = 177630994, arrivals 99/294. -/
theorem cell11_arrivals :
    iter 99 177630994 = 1 ∧ iter 294 1598678945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177630994 ↔ P 1598678945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 177630994 ≠ iter k 1598678945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 75: u = 7331 + 75*8192 = 621731, B = 358117138, arrivals 184/184. -/
theorem cell12_arrivals :
    iter 184 358117138 = 1 ∧ iter 184 3223054241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358117138 ↔ P 3223054241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 77, value 9605. -/
theorem cell12_meet : iter 77 358117138 = iter 77 3223054241 := by
  decide +kernel
/-- Cell 13 at j = 75: u = 3235 + 75*16384 = 1232035, B = 709652242, arrivals 131/204. -/
theorem cell13_arrivals :
    iter 131 709652242 = 1 ∧ iter 204 6386870177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709652242 ↔ P 6386870177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 709652242 ≠ iter k 6386870177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 75: u = 11427 + 75*32768 = 2469027, B = 1422159634, arrivals 121/289. -/
theorem cell14_arrivals :
    iter 121 1422159634 = 1 ∧ iter 289 12799436705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1422159634 ↔ P 12799436705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 288, value 2. -/
theorem cell14_meet : iter 288 1422159634 = iter 288 12799436705 := by
  decide +kernel
/-- Cell 16 at j = 75: u = 27811 + 75*131072 = 9858211, B = 5678329618, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 5678329618 = 1 ∧ iter 104 51104966561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5678329618 ↔ P 51104966561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 2000801. -/
theorem cell16_meet : iter 40 5678329618 = iter 40 51104966561 := by
  decide +kernel
/-- Cell 17 at j = 75: u = 224419 + 75*262144 = 19885219, B = 11453886226, arrivals 162/162. -/
theorem cell17_arrivals :
    iter 162 11453886226 = 1 ∧ iter 162 103084976033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11453886226 ↔ P 103084976033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 20. -/
theorem cell17_meet : iter 156 11453886226 = iter 156 103084976033 := by
  decide +kernel
/-- Cell 18 at j = 75: u = 93347 + 75*524288 = 39414947, B = 22703009554, arrivals 209/220. -/
theorem cell18_arrivals :
    iter 209 22703009554 = 1 ∧ iter 220 204327085985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22703009554 ↔ P 204327085985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 22703009554 ≠ iter k 204327085985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 75: u = 409824419 + 75*452984832 = 34383686819, B = 19805003607826, arrivals 206/141. -/
theorem cell28_arrivals :
    iter 206 19805003607826 = 1 ∧ iter 141 178245032470433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19805003607826 ↔ P 178245032470433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 19805003607826 ≠ iter k 178245032470433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 75: [0, 1, 2, 7, 8, 9, 10, 11, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 86482 ≠ iter k 778337 ∧
    iter k 173458 ≠ iter k 1561121 ∧
    iter k 349714 ≠ iter k 3147425 ∧
    iter k 11079442 ≠ iter k 99714977 ∧
    iter k 22359826 ≠ iter k 201238433 ∧
    iter k 44625682 ≠ iter k 401631137 ∧
    iter k 88567570 ≠ iter k 797108129 ∧
    iter k 177630994 ≠ iter k 1598678945 ∧
    iter k 709652242 ≠ iter k 6386870177 ∧
    iter k 22703009554 ≠ iter k 204327085985 ∧
    iter k 19805003607826 ≠ iter k 178245032470433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ75
