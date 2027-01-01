set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3501.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3501, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3501 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3501.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3501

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










/-- Cell 0 at j = 3501: u = 0 + 3501*2 = 7002, B = 4033234, arrivals 149/122. -/
theorem cell0_arrivals :
    iter 149 4033234 = 1 ∧ iter 122 36299105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4033234 ↔ P 36299105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4033234 ≠ iter k 36299105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3501: u = 1 + 3501*4 = 14005, B = 8066962, arrivals 66/131. -/
theorem cell1_arrivals :
    iter 66 8066962 = 1 ∧ iter 131 72602657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8066962 ↔ P 72602657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8066962 ≠ iter k 72602657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3501: u = 7 + 3501*8 = 28015, B = 16136722, arrivals 151/124. -/
theorem cell2_arrivals :
    iter 151 16136722 = 1 ∧ iter 124 145230497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16136722 ↔ P 145230497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16136722 ≠ iter k 145230497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3501: u = 11 + 3501*16 = 56027, B = 32271634, arrivals 87/171. -/
theorem cell3_arrivals :
    iter 87 32271634 = 1 ∧ iter 171 290444705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32271634 ↔ P 290444705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 32271634 = iter 170 290444705 := by
  decide +kernel
/-- Cell 4 at j = 3501: u = 19 + 3501*32 = 112051, B = 64541458, arrivals 153/172. -/
theorem cell4_arrivals :
    iter 153 64541458 = 1 ∧ iter 172 580873121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64541458 ↔ P 580873121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64541458 ≠ iter k 580873121 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3501: u = 3 + 3501*64 = 224067, B = 129062674, arrivals 219/219. -/
theorem cell5_arrivals :
    iter 219 129062674 = 1 ∧ iter 219 1161564065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129062674 ↔ P 1161564065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 66304190. -/
theorem cell5_meet : iter 39 129062674 = iter 39 1161564065 := by
  decide +kernel
/-- Cell 6 at j = 3501: u = 99 + 3501*128 = 448227, B = 258178834, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 258178834 = 1 ∧ iter 98 2323609505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258178834 ↔ P 2323609505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 31051466. -/
theorem cell6_meet : iter 30 258178834 = iter 30 2323609505 := by
  decide +kernel
/-- Cell 7 at j = 3501: u = 35 + 3501*256 = 896291, B = 516263698, arrivals 129/235. -/
theorem cell7_arrivals :
    iter 129 516263698 = 1 ∧ iter 235 4646373281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516263698 ↔ P 4646373281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 234, value 2. -/
theorem cell7_meet : iter 234 516263698 = iter 234 4646373281 := by
  decide +kernel
/-- Cell 8 at j = 3501: u = 419 + 3501*512 = 1792931, B = 1032728338, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1032728338 = 1 ∧ iter 100 9294555041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032728338 ↔ P 9294555041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 1725104. -/
theorem cell8_meet : iter 33 1032728338 = iter 33 9294555041 := by
  decide +kernel
/-- Cell 9 at j = 3501: u = 675 + 3501*1024 = 3585699, B = 2065362706, arrivals 93/237. -/
theorem cell9_arrivals :
    iter 93 2065362706 = 1 ∧ iter 237 18588264353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2065362706 ↔ P 18588264353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 2065362706 = iter 236 18588264353 := by
  decide +kernel
/-- Cell 10 at j = 3501: u = 163 + 3501*2048 = 7170211, B = 4130041618, arrivals 132/281. -/
theorem cell10_arrivals :
    iter 132 4130041618 = 1 ∧ iter 281 37170374561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4130041618 ↔ P 37170374561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4130041618 ≠ iter k 37170374561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3501: u = 1187 + 3501*4096 = 14341283, B = 8260579090, arrivals 155/141. -/
theorem cell11_arrivals :
    iter 155 8260579090 = 1 ∧ iter 141 74345211809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8260579090 ↔ P 74345211809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 8260579090 = iter 154 74345211809 := by
  decide +kernel
/-- Cell 12 at j = 3501: u = 7331 + 3501*8192 = 28687523, B = 16524013330, arrivals 134/180. -/
theorem cell12_arrivals :
    iter 134 16524013330 = 1 ∧ iter 180 148716119969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16524013330 ↔ P 148716119969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 16524013330 = iter 179 148716119969 := by
  decide +kernel
/-- Cell 13 at j = 3501: u = 3235 + 3501*16384 = 57363619, B = 33041444626, arrivals 162/181. -/
theorem cell13_arrivals :
    iter 162 33041444626 = 1 ∧ iter 181 297373001633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33041444626 ↔ P 297373001633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33041444626 ≠ iter k 297373001633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3501: u = 11427 + 3501*32768 = 114732195, B = 66085744402, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 66085744402 = 1 ∧ iter 182 594771699617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66085744402 ↔ P 594771699617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 35405192. -/
theorem cell14_meet : iter 60 66085744402 = iter 60 594771699617 := by
  decide +kernel
/-- Cell 16 at j = 3501: u = 27811 + 3501*131072 = 458910883, B = 264332668690, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 264332668690 = 1 ∧ iter 184 2378994018209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264332668690 ↔ P 2378994018209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 93139436. -/
theorem cell16_meet : iter 40 264332668690 = iter 40 2378994018209 := by
  decide +kernel
/-- Cell 17 at j = 3501: u = 224419 + 3501*262144 = 917990563, B = 528762564370, arrivals 109/128. -/
theorem cell17_arrivals :
    iter 109 528762564370 = 1 ∧ iter 128 4758863079329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528762564370 ↔ P 4758863079329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 528762564370 ≠ iter k 4758863079329 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3501: u = 93347 + 3501*524288 = 1835625635, B = 1057320365842, arrivals 140/224. -/
theorem cell18_arrivals :
    iter 140 1057320365842 = 1 ∧ iter 224 9515883292577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057320365842 ↔ P 9515883292577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1057320365842 = iter 223 9515883292577 := by
  decide +kernel
/-- Cell 28 at j = 3501: u = 409824419 + 3501*452984832 = 1586309721251, B = 913714399440658, arrivals 191/294. -/
theorem cell28_arrivals :
    iter 191 913714399440658 = 1 ∧ iter 294 8223429594965921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913714399440658 ↔ P 8223429594965921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 913714399440658 ≠ iter k 8223429594965921 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3501: [0, 1, 2, 4, 10, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4033234 ≠ iter k 36299105 ∧
    iter k 8066962 ≠ iter k 72602657 ∧
    iter k 16136722 ≠ iter k 145230497 ∧
    iter k 64541458 ≠ iter k 580873121 ∧
    iter k 4130041618 ≠ iter k 37170374561 ∧
    iter k 33041444626 ≠ iter k 297373001633 ∧
    iter k 528762564370 ≠ iter k 4758863079329 ∧
    iter k 913714399440658 ≠ iter k 8223429594965921 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3501
