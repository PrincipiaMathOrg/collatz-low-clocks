set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 885.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 885, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 885 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 885.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ885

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










/-- Cell 0 at j = 885: u = 0 + 885*2 = 1770, B = 1019602, arrivals 101/93. -/
theorem cell0_arrivals :
    iter 101 1019602 = 1 ∧ iter 93 9176417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019602 ↔ P 9176417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1019602 = iter 100 9176417 := by
  decide +kernel
/-- Cell 1 at j = 885: u = 1 + 885*4 = 3541, B = 2039698, arrivals 129/129. -/
theorem cell1_arrivals :
    iter 129 2039698 = 1 ∧ iter 129 18357281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2039698 ↔ P 18357281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 19406. -/
theorem cell1_meet : iter 40 2039698 = iter 40 18357281 := by
  decide +kernel
/-- Cell 2 at j = 885: u = 7 + 885*8 = 7087, B = 4082194, arrivals 111/122. -/
theorem cell2_arrivals :
    iter 111 4082194 = 1 ∧ iter 122 36739745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4082194 ↔ P 36739745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4082194 ≠ iter k 36739745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 885: u = 11 + 885*16 = 14171, B = 8162578, arrivals 158/93. -/
theorem cell3_arrivals :
    iter 158 8162578 = 1 ∧ iter 93 73463201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8162578 ↔ P 73463201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8162578 ≠ iter k 73463201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 885: u = 19 + 885*32 = 28339, B = 16323346, arrivals 94/97. -/
theorem cell4_arrivals :
    iter 94 16323346 = 1 ∧ iter 97 146910113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16323346 ↔ P 146910113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16323346 ≠ iter k 146910113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 885: u = 3 + 885*64 = 56643, B = 32626450, arrivals 98/133. -/
theorem cell5_arrivals :
    iter 98 32626450 = 1 ∧ iter 133 293638049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32626450 ↔ P 293638049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 32626450 ≠ iter k 293638049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 885: u = 99 + 885*128 = 113379, B = 65306386, arrivals 172/126. -/
theorem cell6_arrivals :
    iter 172 65306386 = 1 ∧ iter 126 587757473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65306386 ↔ P 587757473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 65306386 = iter 171 587757473 := by
  decide +kernel
/-- Cell 7 at j = 885: u = 35 + 885*256 = 226595, B = 130518802, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 130518802 = 1 ∧ iter 100 1174669217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130518802 ↔ P 1174669217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 79, value 7877. -/
theorem cell7_meet : iter 79 130518802 = iter 79 1174669217 := by
  decide +kernel
/-- Cell 8 at j = 885: u = 419 + 885*512 = 453539, B = 261238546, arrivals 155/66. -/
theorem cell8_arrivals :
    iter 155 261238546 = 1 ∧ iter 66 2351146913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261238546 ↔ P 2351146913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 261238546 ≠ iter k 2351146913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 885: u = 675 + 885*1024 = 906915, B = 522383122, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 522383122 = 1 ∧ iter 83 4701448097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522383122 ↔ P 4701448097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 37231184. -/
theorem cell9_meet : iter 26 522383122 = iter 26 4701448097 := by
  decide +kernel
/-- Cell 10 at j = 885: u = 163 + 885*2048 = 1812643, B = 1044082450, arrivals 157/168. -/
theorem cell10_arrivals :
    iter 157 1044082450 = 1 ∧ iter 168 9396742049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044082450 ↔ P 9396742049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1044082450 ≠ iter k 9396742049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 885: u = 1187 + 885*4096 = 3626147, B = 2088660754, arrivals 196/177. -/
theorem cell11_arrivals :
    iter 196 2088660754 = 1 ∧ iter 177 18797946785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2088660754 ↔ P 18797946785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2088660754 ≠ iter k 18797946785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 885: u = 7331 + 885*8192 = 7257251, B = 4180176658, arrivals 121/159. -/
theorem cell12_arrivals :
    iter 121 4180176658 = 1 ∧ iter 159 37621589921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4180176658 ↔ P 37621589921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 4180176658 = iter 158 37621589921 := by
  decide +kernel
/-- Cell 13 at j = 885: u = 3235 + 885*16384 = 14503075, B = 8353771282, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 8353771282 = 1 ∧ iter 141 75183941537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8353771282 ↔ P 75183941537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 9302942. -/
theorem cell13_meet : iter 32 8353771282 = iter 32 75183941537 := by
  decide +kernel
/-- Cell 14 at j = 885: u = 11427 + 885*32768 = 29011107, B = 16710397714, arrivals 180/221. -/
theorem cell14_arrivals :
    iter 180 16710397714 = 1 ∧ iter 221 150393579425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16710397714 ↔ P 150393579425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16710397714 ≠ iter k 150393579425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 885: u = 27811 + 885*131072 = 116026531, B = 66831281938, arrivals 106/209. -/
theorem cell16_arrivals :
    iter 106 66831281938 = 1 ∧ iter 209 601481537441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66831281938 ↔ P 601481537441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 66831281938 ≠ iter k 601481537441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 885: u = 224419 + 885*262144 = 232221859, B = 133759790866, arrivals 110/164. -/
theorem cell17_arrivals :
    iter 110 133759790866 = 1 ∧ iter 164 1203838117793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133759790866 ↔ P 1203838117793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 133759790866 = iter 163 1203838117793 := by
  decide +kernel
/-- Cell 18 at j = 885: u = 93347 + 885*524288 = 464088227, B = 267314818834, arrivals 111/176. -/
theorem cell18_arrivals :
    iter 111 267314818834 = 1 ∧ iter 176 2405833369505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267314818834 ↔ P 2405833369505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 267314818834 ≠ iter k 2405833369505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 885: u = 409824419 + 885*452984832 = 401301400739, B = 231149606825746, arrivals 208/235. -/
theorem cell28_arrivals :
    iter 208 231149606825746 = 1 ∧ iter 235 2080346461431713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231149606825746 ↔ P 2080346461431713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 231149606825746 ≠ iter k 2080346461431713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 885: [2, 3, 4, 5, 8, 10, 11, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4082194 ≠ iter k 36739745 ∧
    iter k 8162578 ≠ iter k 73463201 ∧
    iter k 16323346 ≠ iter k 146910113 ∧
    iter k 32626450 ≠ iter k 293638049 ∧
    iter k 261238546 ≠ iter k 2351146913 ∧
    iter k 1044082450 ≠ iter k 9396742049 ∧
    iter k 2088660754 ≠ iter k 18797946785 ∧
    iter k 16710397714 ≠ iter k 150393579425 ∧
    iter k 66831281938 ≠ iter k 601481537441 ∧
    iter k 267314818834 ≠ iter k 2405833369505 ∧
    iter k 231149606825746 ≠ iter k 2080346461431713 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ885
