set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1635.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1635, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1635 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1635.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1635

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










/-- Cell 0 at j = 1635: u = 0 + 1635*2 = 3270, B = 1883602, arrivals 105/159. -/
theorem cell0_arrivals :
    iter 105 1883602 = 1 ∧ iter 159 16952417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1883602 ↔ P 16952417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 1883602 = iter 158 16952417 := by
  decide +kernel
/-- Cell 1 at j = 1635: u = 1 + 1635*4 = 6541, B = 3767698, arrivals 76/76. -/
theorem cell1_arrivals :
    iter 76 3767698 = 1 ∧ iter 76 33909281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3767698 ↔ P 33909281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 38. -/
theorem cell1_meet : iter 61 3767698 = iter 61 33909281 := by
  decide +kernel
/-- Cell 2 at j = 1635: u = 7 + 1635*8 = 13087, B = 7538194, arrivals 77/180. -/
theorem cell2_arrivals :
    iter 77 7538194 = 1 ∧ iter 180 67843745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7538194 ↔ P 67843745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7538194 ≠ iter k 67843745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1635: u = 11 + 1635*16 = 26171, B = 15074578, arrivals 162/105. -/
theorem cell3_arrivals :
    iter 162 15074578 = 1 ∧ iter 105 135671201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15074578 ↔ P 135671201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15074578 ≠ iter k 135671201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1635: u = 19 + 1635*32 = 52339, B = 30147346, arrivals 109/125. -/
theorem cell4_arrivals :
    iter 109 30147346 = 1 ∧ iter 125 271326113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30147346 ↔ P 271326113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 30147346 = iter 124 271326113 := by
  decide +kernel
/-- Cell 5 at j = 1635: u = 3 + 1635*64 = 104643, B = 60274450, arrivals 64/164. -/
theorem cell5_arrivals :
    iter 64 60274450 = 1 ∧ iter 164 542470049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60274450 ↔ P 542470049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 60274450 = iter 163 542470049 := by
  decide +kernel
/-- Cell 6 at j = 1635: u = 99 + 1635*128 = 209379, B = 120602386, arrivals 111/184. -/
theorem cell6_arrivals :
    iter 111 120602386 = 1 ∧ iter 184 1085421473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120602386 ↔ P 1085421473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 120602386 ≠ iter k 1085421473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1635: u = 35 + 1635*256 = 418595, B = 241110802, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 241110802 = 1 ∧ iter 112 2169997217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241110802 ↔ P 2169997217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 9569. -/
theorem cell7_meet : iter 59 241110802 = iter 59 2169997217 := by
  decide +kernel
/-- Cell 8 at j = 1635: u = 419 + 1635*512 = 837539, B = 482422546, arrivals 83/132. -/
theorem cell8_arrivals :
    iter 83 482422546 = 1 ∧ iter 132 4341802913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482422546 ↔ P 4341802913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 482422546 ≠ iter k 4341802913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1635: u = 675 + 1635*1024 = 1674915, B = 964751122, arrivals 111/130. -/
theorem cell9_arrivals :
    iter 111 964751122 = 1 ∧ iter 130 8682760097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964751122 ↔ P 8682760097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 964751122 ≠ iter k 8682760097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1635: u = 163 + 1635*2048 = 3348643, B = 1928818450, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 1928818450 = 1 ∧ iter 131 17359366049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1928818450 ↔ P 17359366049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 2038898. -/
theorem cell10_meet : iter 40 1928818450 = iter 40 17359366049 := by
  decide +kernel
/-- Cell 11 at j = 1635: u = 1187 + 1635*4096 = 6698147, B = 3858132754, arrivals 189/208. -/
theorem cell11_arrivals :
    iter 189 3858132754 = 1 ∧ iter 208 34723194785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3858132754 ↔ P 34723194785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3858132754 ≠ iter k 34723194785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1635: u = 7331 + 1635*8192 = 13401251, B = 7719120658, arrivals 117/228. -/
theorem cell12_arrivals :
    iter 117 7719120658 = 1 ∧ iter 228 69472085921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7719120658 ↔ P 69472085921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7719120658 ≠ iter k 69472085921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1635: u = 3235 + 1635*16384 = 26791075, B = 15431659282, arrivals 199/172. -/
theorem cell13_arrivals :
    iter 199 15431659282 = 1 ∧ iter 172 138884933537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15431659282 ↔ P 138884933537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15431659282 ≠ iter k 138884933537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1635: u = 11427 + 1635*32768 = 53587107, B = 30866173714, arrivals 173/173. -/
theorem cell14_arrivals :
    iter 173 30866173714 = 1 ∧ iter 173 277795563425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30866173714 ↔ P 277795563425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 101. -/
theorem cell14_meet : iter 155 30866173714 = iter 155 277795563425 := by
  decide +kernel
/-- Cell 16 at j = 1635: u = 27811 + 1635*131072 = 214330531, B = 123454385938, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 123454385938 = 1 ∧ iter 202 1111089473441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123454385938 ↔ P 1111089473441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 366617306. -/
theorem cell16_meet : iter 29 123454385938 = iter 29 1111089473441 := by
  decide +kernel
/-- Cell 17 at j = 1635: u = 224419 + 1635*262144 = 428829859, B = 247005998866, arrivals 149/141. -/
theorem cell17_arrivals :
    iter 149 247005998866 = 1 ∧ iter 141 2223053989793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247005998866 ↔ P 2223053989793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 247005998866 = iter 148 2223053989793 := by
  decide +kernel
/-- Cell 18 at j = 1635: u = 93347 + 1635*524288 = 857304227, B = 493807234834, arrivals 150/204. -/
theorem cell18_arrivals :
    iter 150 493807234834 = 1 ∧ iter 204 4444265113505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493807234834 ↔ P 4444265113505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 493807234834 = iter 203 4444265113505 := by
  decide +kernel
/-- Cell 28 at j = 1635: u = 409824419 + 1635*452984832 = 741040024739, B = 426839054249746, arrivals 266/266. -/
theorem cell28_arrivals :
    iter 266 426839054249746 = 1 ∧ iter 266 3841551488247713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426839054249746 ↔ P 3841551488247713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 37727432. -/
theorem cell28_meet : iter 90 426839054249746 = iter 90 3841551488247713 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1635: [2, 3, 6, 8, 9, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7538194 ≠ iter k 67843745 ∧
    iter k 15074578 ≠ iter k 135671201 ∧
    iter k 120602386 ≠ iter k 1085421473 ∧
    iter k 482422546 ≠ iter k 4341802913 ∧
    iter k 964751122 ≠ iter k 8682760097 ∧
    iter k 3858132754 ≠ iter k 34723194785 ∧
    iter k 7719120658 ≠ iter k 69472085921 ∧
    iter k 15431659282 ≠ iter k 138884933537 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1635
