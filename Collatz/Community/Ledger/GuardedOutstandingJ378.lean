set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 378.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 378, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 378 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 378.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ378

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










/-- Cell 0 at j = 378: u = 0 + 378*2 = 756, B = 435538, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 435538 = 1 ∧ iter 103 3919841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435538 ↔ P 3919841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 38. -/
theorem cell0_meet : iter 88 435538 = iter 88 3919841 := by
  decide +kernel
/-- Cell 1 at j = 378: u = 1 + 378*4 = 1513, B = 871570, arrivals 123/104. -/
theorem cell1_arrivals :
    iter 123 871570 = 1 ∧ iter 104 7844129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871570 ↔ P 7844129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 871570 ≠ iter k 7844129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 378: u = 7 + 378*8 = 3031, B = 1745938, arrivals 59/124. -/
theorem cell2_arrivals :
    iter 59 1745938 = 1 ∧ iter 124 15713441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1745938 ↔ P 15713441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1745938 ≠ iter k 15713441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 378: u = 11 + 378*16 = 6059, B = 3490066, arrivals 60/106. -/
theorem cell3_arrivals :
    iter 60 3490066 = 1 ∧ iter 106 31410593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3490066 ↔ P 31410593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 3490066 = iter 105 31410593 := by
  decide +kernel
/-- Cell 4 at j = 378: u = 19 + 378*32 = 12115, B = 6978322, arrivals 126/134. -/
theorem cell4_arrivals :
    iter 126 6978322 = 1 ∧ iter 134 62804897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6978322 ↔ P 62804897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 6978322 = iter 133 62804897 := by
  decide +kernel
/-- Cell 5 at j = 378: u = 3 + 378*64 = 24195, B = 13936402, arrivals 173/89. -/
theorem cell5_arrivals :
    iter 173 13936402 = 1 ∧ iter 89 125427617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13936402 ↔ P 125427617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 13936402 = iter 172 125427617 := by
  decide +kernel
/-- Cell 6 at j = 378: u = 99 + 378*128 = 48483, B = 27926290, arrivals 136/128. -/
theorem cell6_arrivals :
    iter 136 27926290 = 1 ∧ iter 128 251336609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27926290 ↔ P 251336609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 27926290 = iter 135 251336609 := by
  decide +kernel
/-- Cell 7 at j = 378: u = 35 + 378*256 = 96803, B = 55758610, arrivals 175/167. -/
theorem cell7_arrivals :
    iter 175 55758610 = 1 ∧ iter 167 501827489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55758610 ↔ P 501827489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 55758610 = iter 174 501827489 := by
  decide +kernel
/-- Cell 8 at j = 378: u = 419 + 378*512 = 193955, B = 111718162, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 111718162 = 1 ∧ iter 138 1005463457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111718162 ↔ P 1005463457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 42465890. -/
theorem cell8_meet : iter 22 111718162 = iter 22 1005463457 := by
  decide +kernel
/-- Cell 9 at j = 378: u = 675 + 378*1024 = 387747, B = 223342354, arrivals 139/112. -/
theorem cell9_arrivals :
    iter 139 223342354 = 1 ∧ iter 112 2010081185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223342354 ↔ P 2010081185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 223342354 ≠ iter k 2010081185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 378: u = 163 + 378*2048 = 774307, B = 446000914, arrivals 151/151. -/
theorem cell10_arrivals :
    iter 151 446000914 = 1 ∧ iter 151 4014008225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446000914 ↔ P 4014008225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 218234. -/
theorem cell10_meet : iter 95 446000914 = iter 95 4014008225 := by
  decide +kernel
/-- Cell 11 at j = 378: u = 1187 + 378*4096 = 1549475, B = 892497682, arrivals 133/117. -/
theorem cell11_arrivals :
    iter 133 892497682 = 1 ∧ iter 117 8032479137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892497682 ↔ P 8032479137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 892497682 = iter 132 8032479137 := by
  decide +kernel
/-- Cell 12 at j = 378: u = 7331 + 378*8192 = 3103907, B = 1787850514, arrivals 115/172. -/
theorem cell12_arrivals :
    iter 115 1787850514 = 1 ∧ iter 172 16090654625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1787850514 ↔ P 16090654625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1787850514 ≠ iter k 16090654625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 378: u = 3235 + 378*16384 = 6196387, B = 3569118994, arrivals 127/97. -/
theorem cell13_arrivals :
    iter 127 3569118994 = 1 ∧ iter 97 32122070945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3569118994 ↔ P 32122070945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 3569118994 = iter 126 32122070945 := by
  decide +kernel
/-- Cell 14 at j = 378: u = 11427 + 378*32768 = 12397731, B = 7141093138, arrivals 120/144. -/
theorem cell14_arrivals :
    iter 120 7141093138 = 1 ∧ iter 144 64269838241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7141093138 ↔ P 64269838241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 7141093138 = iter 143 64269838241 := by
  decide +kernel
/-- Cell 16 at j = 378: u = 27811 + 378*131072 = 49573027, B = 28554063634, arrivals 119/122. -/
theorem cell16_arrivals :
    iter 119 28554063634 = 1 ∧ iter 122 256986572705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28554063634 ↔ P 256986572705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 28554063634 ≠ iter k 256986572705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 378: u = 224419 + 378*262144 = 99314851, B = 57205354258, arrivals 101/120. -/
theorem cell17_arrivals :
    iter 101 57205354258 = 1 ∧ iter 120 514848188321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57205354258 ↔ P 514848188321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 57205354258 ≠ iter k 514848188321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 378: u = 93347 + 378*524288 = 198274211, B = 114205945618, arrivals 121/262. -/
theorem cell18_arrivals :
    iter 121 114205945618 = 1 ∧ iter 262 1027853510561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114205945618 ↔ P 1027853510561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 114205945618 ≠ iter k 1027853510561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 378: u = 409824419 + 378*452984832 = 171638090915, B = 98863540367122, arrivals 191/294. -/
theorem cell28_arrivals :
    iter 191 98863540367122 = 1 ∧ iter 294 889771863304097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98863540367122 ↔ P 889771863304097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 98863540367122 ≠ iter k 889771863304097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 378: [1, 2, 9, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 871570 ≠ iter k 7844129 ∧
    iter k 1745938 ≠ iter k 15713441 ∧
    iter k 223342354 ≠ iter k 2010081185 ∧
    iter k 1787850514 ≠ iter k 16090654625 ∧
    iter k 28554063634 ≠ iter k 256986572705 ∧
    iter k 57205354258 ≠ iter k 514848188321 ∧
    iter k 114205945618 ≠ iter k 1027853510561 ∧
    iter k 98863540367122 ≠ iter k 889771863304097 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ378
