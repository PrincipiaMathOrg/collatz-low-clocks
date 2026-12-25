set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 863.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 863, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 863 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 863.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ863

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










/-- Cell 0 at j = 863: u = 0 + 863*2 = 1726, B = 994258, arrivals 82/120. -/
theorem cell0_arrivals :
    iter 82 994258 = 1 ∧ iter 120 8948321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994258 ↔ P 8948321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 994258 = iter 119 8948321 := by
  decide +kernel
/-- Cell 1 at j = 863: u = 1 + 863*4 = 3453, B = 1989010, arrivals 48/83. -/
theorem cell1_arrivals :
    iter 48 1989010 = 1 ∧ iter 83 17901089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1989010 ↔ P 17901089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1989010 ≠ iter k 17901089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 863: u = 7 + 863*8 = 6911, B = 3980818, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 3980818 = 1 ∧ iter 84 35827361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3980818 ↔ P 35827361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 94574. -/
theorem cell2_meet : iter 26 3980818 = iter 26 35827361 := by
  decide +kernel
/-- Cell 3 at j = 863: u = 11 + 863*16 = 13819, B = 7959826, arrivals 104/142. -/
theorem cell3_arrivals :
    iter 104 7959826 = 1 ∧ iter 142 71638433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7959826 ↔ P 71638433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 7959826 = iter 141 71638433 := by
  decide +kernel
/-- Cell 4 at j = 863: u = 19 + 863*32 = 27635, B = 15917842, arrivals 51/113. -/
theorem cell4_arrivals :
    iter 51 15917842 = 1 ∧ iter 113 143260577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15917842 ↔ P 143260577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 15917842 = iter 112 143260577 := by
  decide +kernel
/-- Cell 5 at j = 863: u = 3 + 863*64 = 55235, B = 31815442, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 31815442 = 1 ∧ iter 114 286338977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31815442 ↔ P 286338977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 127694. -/
theorem cell5_meet : iter 46 31815442 = iter 46 286338977 := by
  decide +kernel
/-- Cell 6 at j = 863: u = 99 + 863*128 = 110563, B = 63684370, arrivals 115/126. -/
theorem cell6_arrivals :
    iter 115 63684370 = 1 ∧ iter 126 573159329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63684370 ↔ P 573159329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 63684370 ≠ iter k 573159329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 863: u = 35 + 863*256 = 220963, B = 127274770, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 127274770 = 1 ∧ iter 146 1145472929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127274770 ↔ P 1145472929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 28669160. -/
theorem cell7_meet : iter 18 127274770 = iter 18 1145472929 := by
  decide +kernel
/-- Cell 8 at j = 863: u = 419 + 863*512 = 442275, B = 254750482, arrivals 128/169. -/
theorem cell8_arrivals :
    iter 128 254750482 = 1 ∧ iter 169 2292754337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254750482 ↔ P 2292754337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 254750482 ≠ iter k 2292754337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 863: u = 675 + 863*1024 = 884387, B = 509406994, arrivals 110/137. -/
theorem cell9_arrivals :
    iter 110 509406994 = 1 ∧ iter 137 4584662945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509406994 ↔ P 4584662945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 509406994 ≠ iter k 4584662945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 863: u = 163 + 863*2048 = 1767587, B = 1018130194, arrivals 92/168. -/
theorem cell10_arrivals :
    iter 92 1018130194 = 1 ∧ iter 168 9163171745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018130194 ↔ P 9163171745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 1018130194 = iter 167 9163171745 := by
  decide +kernel
/-- Cell 11 at j = 863: u = 1187 + 863*4096 = 3536035, B = 2036756242, arrivals 196/204. -/
theorem cell11_arrivals :
    iter 196 2036756242 = 1 ∧ iter 204 18330806177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2036756242 ↔ P 18330806177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 2036756242 = iter 203 18330806177 := by
  decide +kernel
/-- Cell 12 at j = 863: u = 7331 + 863*8192 = 7077027, B = 4076367634, arrivals 121/281. -/
theorem cell12_arrivals :
    iter 121 4076367634 = 1 ∧ iter 281 36687308705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4076367634 ↔ P 36687308705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 280, value 2. -/
theorem cell12_meet : iter 280 4076367634 = iter 280 36687308705 := by
  decide +kernel
/-- Cell 13 at j = 863: u = 3235 + 863*16384 = 14142627, B = 8146153234, arrivals 95/198. -/
theorem cell13_arrivals :
    iter 95 8146153234 = 1 ∧ iter 198 73315379105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8146153234 ↔ P 73315379105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8146153234 ≠ iter k 73315379105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 863: u = 11427 + 863*32768 = 28290211, B = 16295161618, arrivals 96/199. -/
theorem cell14_arrivals :
    iter 96 16295161618 = 1 ∧ iter 199 146656454561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16295161618 ↔ P 146656454561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16295161618 ≠ iter k 146656454561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 863: u = 27811 + 863*131072 = 113142947, B = 65170337554, arrivals 125/201. -/
theorem cell16_arrivals :
    iter 125 65170337554 = 1 ∧ iter 201 586533037985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65170337554 ↔ P 586533037985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 65170337554 = iter 200 586533037985 := by
  decide +kernel
/-- Cell 17 at j = 863: u = 224419 + 863*262144 = 226454691, B = 130437902098, arrivals 156/126. -/
theorem cell17_arrivals :
    iter 156 130437902098 = 1 ∧ iter 126 1173941118881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130437902098 ↔ P 1173941118881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 130437902098 = iter 155 1173941118881 := by
  decide +kernel
/-- Cell 18 at j = 863: u = 93347 + 863*524288 = 452553891, B = 260671041298, arrivals 203/241. -/
theorem cell18_arrivals :
    iter 203 260671041298 = 1 ∧ iter 241 2346039371681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260671041298 ↔ P 2346039371681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 260671041298 = iter 240 2346039371681 := by
  decide +kernel
/-- Cell 28 at j = 863: u = 409824419 + 863*452984832 = 391335734435, B = 225409383034642, arrivals 292/219. -/
theorem cell28_arrivals :
    iter 292 225409383034642 = 1 ∧ iter 219 2028684447311777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225409383034642 ↔ P 2028684447311777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 225409383034642 ≠ iter k 2028684447311777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 863: [1, 6, 8, 9, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1989010 ≠ iter k 17901089 ∧
    iter k 63684370 ≠ iter k 573159329 ∧
    iter k 254750482 ≠ iter k 2292754337 ∧
    iter k 509406994 ≠ iter k 4584662945 ∧
    iter k 8146153234 ≠ iter k 73315379105 ∧
    iter k 16295161618 ≠ iter k 146656454561 ∧
    iter k 225409383034642 ≠ iter k 2028684447311777 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ863
