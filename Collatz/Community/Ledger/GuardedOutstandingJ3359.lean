set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3359.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3359, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3359 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3359.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3359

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










/-- Cell 0 at j = 3359: u = 0 + 3359*2 = 6718, B = 3869650, arrivals 141/263. -/
theorem cell0_arrivals :
    iter 141 3869650 = 1 ∧ iter 263 34826849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3869650 ↔ P 34826849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 262, value 2. -/
theorem cell0_meet : iter 262 3869650 = iter 262 34826849 := by
  decide +kernel
/-- Cell 1 at j = 3359: u = 1 + 3359*4 = 13437, B = 7739794, arrivals 123/142. -/
theorem cell1_arrivals :
    iter 123 7739794 = 1 ∧ iter 142 69658145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7739794 ↔ P 69658145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7739794 ≠ iter k 69658145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3359: u = 7 + 3359*8 = 26879, B = 15482386, arrivals 78/78. -/
theorem cell2_arrivals :
    iter 78 15482386 = 1 ∧ iter 78 139341473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15482386 ↔ P 139341473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 116381. -/
theorem cell2_meet : iter 34 15482386 = iter 34 139341473 := by
  decide +kernel
/-- Cell 3 at j = 3359: u = 11 + 3359*16 = 53755, B = 30962962, arrivals 125/144. -/
theorem cell3_arrivals :
    iter 125 30962962 = 1 ∧ iter 144 278666657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30962962 ↔ P 278666657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30962962 ≠ iter k 278666657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3359: u = 19 + 3359*32 = 107507, B = 61924114, arrivals 56/91. -/
theorem cell4_arrivals :
    iter 56 61924114 = 1 ∧ iter 91 557317025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61924114 ↔ P 557317025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61924114 ≠ iter k 557317025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3359: u = 3 + 3359*64 = 214979, B = 123827986, arrivals 146/127. -/
theorem cell5_arrivals :
    iter 146 123827986 = 1 ∧ iter 127 1114451873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123827986 ↔ P 1114451873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 123827986 ≠ iter k 1114451873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3359: u = 99 + 3359*128 = 430051, B = 247709458, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 247709458 = 1 ∧ iter 128 2229385121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247709458 ↔ P 2229385121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 3368. -/
theorem cell6_meet : iter 97 247709458 = iter 97 2229385121 := by
  decide +kernel
/-- Cell 7 at j = 3359: u = 35 + 3359*256 = 859939, B = 495324946, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 495324946 = 1 ∧ iter 94 4457924513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495324946 ↔ P 4457924513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 111573956. -/
theorem cell7_meet : iter 18 495324946 = iter 18 4457924513 := by
  decide +kernel
/-- Cell 8 at j = 3359: u = 419 + 3359*512 = 1720227, B = 990850834, arrivals 157/149. -/
theorem cell8_arrivals :
    iter 157 990850834 = 1 ∧ iter 149 8917657505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990850834 ↔ P 8917657505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 990850834 = iter 156 8917657505 := by
  decide +kernel
/-- Cell 9 at j = 3359: u = 675 + 3359*1024 = 3440291, B = 1981607698, arrivals 158/150. -/
theorem cell9_arrivals :
    iter 158 1981607698 = 1 ∧ iter 150 17834469281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1981607698 ↔ P 17834469281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 1981607698 = iter 157 17834469281 := by
  decide +kernel
/-- Cell 10 at j = 3359: u = 163 + 3359*2048 = 6879395, B = 3962531602, arrivals 159/132. -/
theorem cell10_arrivals :
    iter 159 3962531602 = 1 ∧ iter 132 35662784417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3962531602 ↔ P 35662784417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3962531602 ≠ iter k 35662784417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3359: u = 1187 + 3359*4096 = 13759651, B = 7925559058, arrivals 152/133. -/
theorem cell11_arrivals :
    iter 152 7925559058 = 1 ∧ iter 133 71330031521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7925559058 ↔ P 71330031521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7925559058 ≠ iter k 71330031521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3359: u = 7331 + 3359*8192 = 27524259, B = 15853973266, arrivals 237/237. -/
theorem cell12_arrivals :
    iter 237 15853973266 = 1 ∧ iter 237 142685759393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15853973266 ↔ P 142685759393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 115, value 436853. -/
theorem cell12_meet : iter 115 15853973266 = iter 115 142685759393 := by
  decide +kernel
/-- Cell 13 at j = 3359: u = 3235 + 3359*16384 = 55037091, B = 31701364498, arrivals 135/173. -/
theorem cell13_arrivals :
    iter 135 31701364498 = 1 ∧ iter 173 285312280481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31701364498 ↔ P 285312280481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 31701364498 = iter 172 285312280481 := by
  decide +kernel
/-- Cell 14 at j = 3359: u = 11427 + 3359*32768 = 110079139, B = 63405584146, arrivals 155/231. -/
theorem cell14_arrivals :
    iter 155 63405584146 = 1 ∧ iter 231 570650257313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63405584146 ↔ P 570650257313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 63405584146 = iter 230 570650257313 := by
  decide +kernel
/-- Cell 16 at j = 3359: u = 27811 + 3359*131072 = 440298659, B = 253612027666, arrivals 100/233. -/
theorem cell16_arrivals :
    iter 100 253612027666 = 1 ∧ iter 233 2282508248993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253612027666 ↔ P 2282508248993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 253612027666 ≠ iter k 2282508248993 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3359: u = 224419 + 3359*262144 = 880766115, B = 507321282322, arrivals 158/288. -/
theorem cell17_arrivals :
    iter 158 507321282322 = 1 ∧ iter 288 4565891540897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507321282322 ↔ P 4565891540897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 287, value 2. -/
theorem cell17_meet : iter 287 507321282322 = iter 287 4565891540897 := by
  decide +kernel
/-- Cell 18 at j = 3359: u = 93347 + 3359*524288 = 1761176739, B = 1014437801746, arrivals 105/167. -/
theorem cell18_arrivals :
    iter 105 1014437801746 = 1 ∧ iter 167 9129940215713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014437801746 ↔ P 9129940215713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1014437801746 = iter 166 9129940215713 := by
  decide +kernel
/-- Cell 28 at j = 3359: u = 409824419 + 3359*452984832 = 1521985875107, B = 876663864061714, arrivals 332/332. -/
theorem cell28_arrivals :
    iter 332 876663864061714 = 1 ∧ iter 332 7889974776555425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876663864061714 ↔ P 7889974776555425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 47. -/
theorem cell28_meet : iter 266 876663864061714 = iter 266 7889974776555425 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3359: [1, 3, 4, 5, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7739794 ≠ iter k 69658145 ∧
    iter k 30962962 ≠ iter k 278666657 ∧
    iter k 61924114 ≠ iter k 557317025 ∧
    iter k 123827986 ≠ iter k 1114451873 ∧
    iter k 3962531602 ≠ iter k 35662784417 ∧
    iter k 7925559058 ≠ iter k 71330031521 ∧
    iter k 253612027666 ≠ iter k 2282508248993 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3359
