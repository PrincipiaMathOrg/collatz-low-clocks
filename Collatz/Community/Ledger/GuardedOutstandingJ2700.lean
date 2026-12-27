set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2700.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2700, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2700 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2700.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2700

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










/-- Cell 0 at j = 2700: u = 0 + 2700*2 = 5400, B = 3110482, arrivals 82/212. -/
theorem cell0_arrivals :
    iter 82 3110482 = 1 ∧ iter 212 27994337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3110482 ↔ P 27994337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 211, value 2. -/
theorem cell0_meet : iter 211 3110482 = iter 211 27994337 := by
  decide +kernel
/-- Cell 1 at j = 2700: u = 1 + 2700*4 = 10801, B = 6221458, arrivals 175/105. -/
theorem cell1_arrivals :
    iter 175 6221458 = 1 ∧ iter 105 55993121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6221458 ↔ P 55993121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6221458 = iter 174 55993121 := by
  decide +kernel
/-- Cell 2 at j = 2700: u = 7 + 2700*8 = 21607, B = 12445714, arrivals 92/176. -/
theorem cell2_arrivals :
    iter 92 12445714 = 1 ∧ iter 176 112011425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12445714 ↔ P 112011425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12445714 = iter 175 112011425 := by
  decide +kernel
/-- Cell 3 at j = 2700: u = 11 + 2700*16 = 43211, B = 24889618, arrivals 123/93. -/
theorem cell3_arrivals :
    iter 123 24889618 = 1 ∧ iter 93 224006561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24889618 ↔ P 224006561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 24889618 = iter 122 224006561 := by
  decide +kernel
/-- Cell 4 at j = 2700: u = 19 + 2700*32 = 86419, B = 49777426, arrivals 108/132. -/
theorem cell4_arrivals :
    iter 108 49777426 = 1 ∧ iter 132 447996833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49777426 ↔ P 447996833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 49777426 = iter 131 447996833 := by
  decide +kernel
/-- Cell 5 at j = 2700: u = 3 + 2700*64 = 172803, B = 99534610, arrivals 133/87. -/
theorem cell5_arrivals :
    iter 133 99534610 = 1 ∧ iter 87 895811489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99534610 ↔ P 895811489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 99534610 = iter 132 895811489 := by
  decide +kernel
/-- Cell 6 at j = 2700: u = 99 + 2700*128 = 345699, B = 199122706, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 199122706 = 1 ∧ iter 142 1792104353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199122706 ↔ P 1792104353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 11213300. -/
theorem cell6_meet : iter 20 199122706 = iter 20 1792104353 := by
  decide +kernel
/-- Cell 7 at j = 2700: u = 35 + 2700*256 = 691235, B = 398151442, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 398151442 = 1 ∧ iter 97 3583362977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398151442 ↔ P 3583362977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39860102. -/
theorem cell7_meet : iter 16 398151442 = iter 16 3583362977 := by
  decide +kernel
/-- Cell 8 at j = 2700: u = 419 + 2700*512 = 1382819, B = 796503826, arrivals 63/117. -/
theorem cell8_arrivals :
    iter 63 796503826 = 1 ∧ iter 117 7168534433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796503826 ↔ P 7168534433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 116, value 2. -/
theorem cell8_meet : iter 116 796503826 = iter 116 7168534433 := by
  decide +kernel
/-- Cell 9 at j = 2700: u = 675 + 2700*1024 = 2765475, B = 1592913682, arrivals 129/113. -/
theorem cell9_arrivals :
    iter 129 1592913682 = 1 ∧ iter 113 14336223137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1592913682 ↔ P 14336223137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 1592913682 = iter 128 14336223137 := by
  decide +kernel
/-- Cell 10 at j = 2700: u = 163 + 2700*2048 = 5529763, B = 3185143570, arrivals 92/203. -/
theorem cell10_arrivals :
    iter 92 3185143570 = 1 ∧ iter 203 28666292129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3185143570 ↔ P 28666292129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3185143570 ≠ iter k 28666292129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2700: u = 1187 + 2700*4096 = 11060387, B = 6370782994, arrivals 115/288. -/
theorem cell11_arrivals :
    iter 115 6370782994 = 1 ∧ iter 288 57337046945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6370782994 ↔ P 57337046945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6370782994 ≠ iter k 57337046945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2700: u = 7331 + 2700*8192 = 22125731, B = 12744421138, arrivals 148/200. -/
theorem cell12_arrivals :
    iter 148 12744421138 = 1 ∧ iter 200 114699790241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12744421138 ↔ P 114699790241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 12744421138 = iter 199 114699790241 := by
  decide +kernel
/-- Cell 13 at j = 2700: u = 3235 + 2700*16384 = 44240035, B = 25482260242, arrivals 217/117. -/
theorem cell13_arrivals :
    iter 217 25482260242 = 1 ∧ iter 117 229340342177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25482260242 ↔ P 229340342177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 25482260242 = iter 216 229340342177 := by
  decide +kernel
/-- Cell 14 at j = 2700: u = 11427 + 2700*32768 = 88485027, B = 50967375634, arrivals 218/218. -/
theorem cell14_arrivals :
    iter 218 50967375634 = 1 ∧ iter 218 458706380705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50967375634 ↔ P 458706380705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 48543257. -/
theorem cell14_meet : iter 56 50967375634 = iter 56 458706380705 := by
  decide +kernel
/-- Cell 16 at j = 2700: u = 27811 + 2700*131072 = 353922211, B = 203859193618, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 203859193618 = 1 ∧ iter 201 1834732742561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203859193618 ↔ P 1834732742561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 155. -/
theorem cell16_meet : iter 146 203859193618 = iter 146 1834732742561 := by
  decide +kernel
/-- Cell 17 at j = 2700: u = 224419 + 2700*262144 = 708013219, B = 407815614226, arrivals 126/210. -/
theorem cell17_arrivals :
    iter 126 407815614226 = 1 ∧ iter 210 3670340528033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407815614226 ↔ P 3670340528033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 407815614226 = iter 209 3670340528033 := by
  decide +kernel
/-- Cell 18 at j = 2700: u = 93347 + 2700*524288 = 1415670947, B = 815426465554, arrivals 154/203. -/
theorem cell18_arrivals :
    iter 154 815426465554 = 1 ∧ iter 203 7338838189985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815426465554 ↔ P 7338838189985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 815426465554 ≠ iter k 7338838189985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2700: u = 409824419 + 2700*452984832 = 1223468870819, B = 704718069591826, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 704718069591826 = 1 ∧ iter 159 6342462626326433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704718069591826 ↔ P 6342462626326433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 93117098162. -/
theorem cell28_meet : iter 43 704718069591826 = iter 43 6342462626326433 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2700: [10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3185143570 ≠ iter k 28666292129 ∧
    iter k 6370782994 ≠ iter k 57337046945 ∧
    iter k 815426465554 ≠ iter k 7338838189985 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2700
