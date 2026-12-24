set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2501.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2501, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2501 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2501.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2501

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










/-- Cell 0 at j = 2501: u = 0 + 2501*2 = 5002, B = 2881234, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 2881234 = 1 ∧ iter 74 25931105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2881234 ↔ P 25931105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 7220. -/
theorem cell0_meet : iter 34 2881234 = iter 34 25931105 := by
  decide +kernel
/-- Cell 1 at j = 2501: u = 1 + 2501*4 = 10005, B = 5762962, arrivals 151/132. -/
theorem cell1_arrivals :
    iter 151 5762962 = 1 ∧ iter 132 51866657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5762962 ↔ P 51866657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5762962 ≠ iter k 51866657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2501: u = 7 + 2501*8 = 20015, B = 11528722, arrivals 84/152. -/
theorem cell2_arrivals :
    iter 84 11528722 = 1 ∧ iter 152 103758497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11528722 ↔ P 103758497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 11528722 = iter 151 103758497 := by
  decide +kernel
/-- Cell 3 at j = 2501: u = 11 + 2501*16 = 40027, B = 23055634, arrivals 153/253. -/
theorem cell3_arrivals :
    iter 153 23055634 = 1 ∧ iter 253 207500705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23055634 ↔ P 207500705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 252, value 2. -/
theorem cell3_meet : iter 252 23055634 = iter 252 207500705 := by
  decide +kernel
/-- Cell 4 at j = 2501: u = 19 + 2501*32 = 80051, B = 46109458, arrivals 86/154. -/
theorem cell4_arrivals :
    iter 86 46109458 = 1 ∧ iter 154 414985121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46109458 ↔ P 414985121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 46109458 = iter 153 414985121 := by
  decide +kernel
/-- Cell 5 at j = 2501: u = 3 + 2501*64 = 160067, B = 92198674, arrivals 201/201. -/
theorem cell5_arrivals :
    iter 201 92198674 = 1 ∧ iter 201 829788065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92198674 ↔ P 829788065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 98, value 456770. -/
theorem cell5_meet : iter 98 92198674 = iter 98 829788065 := by
  decide +kernel
/-- Cell 6 at j = 2501: u = 99 + 2501*128 = 320227, B = 184450834, arrivals 294/156. -/
theorem cell6_arrivals :
    iter 294 184450834 = 1 ∧ iter 156 1660057505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184450834 ↔ P 1660057505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 293, value 2. -/
theorem cell6_meet : iter 293 184450834 = iter 293 1660057505 := by
  decide +kernel
/-- Cell 7 at j = 2501: u = 35 + 2501*256 = 640291, B = 368807698, arrivals 141/146. -/
theorem cell7_arrivals :
    iter 141 368807698 = 1 ∧ iter 146 3319269281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368807698 ↔ P 3319269281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 368807698 ≠ iter k 3319269281 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2501: u = 419 + 2501*512 = 1280931, B = 737816338, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 737816338 = 1 ∧ iter 158 6640347041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737816338 ↔ P 6640347041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 911. -/
theorem cell8_meet : iter 129 737816338 = iter 129 6640347041 := by
  decide +kernel
/-- Cell 9 at j = 2501: u = 675 + 2501*1024 = 2561699, B = 1475538706, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1475538706 = 1 ∧ iter 140 13279848353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1475538706 ↔ P 13279848353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 13145537. -/
theorem cell9_meet : iter 29 1475538706 = iter 29 13279848353 := by
  decide +kernel
/-- Cell 10 at j = 2501: u = 163 + 2501*2048 = 5122211, B = 2950393618, arrivals 149/206. -/
theorem cell10_arrivals :
    iter 149 2950393618 = 1 ∧ iter 206 26553542561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2950393618 ↔ P 26553542561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2950393618 ≠ iter k 26553542561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2501: u = 1187 + 2501*4096 = 10245283, B = 5901283090, arrivals 85/272. -/
theorem cell11_arrivals :
    iter 85 5901283090 = 1 ∧ iter 272 53111547809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5901283090 ↔ P 53111547809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5901283090 ≠ iter k 53111547809 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2501: u = 7331 + 2501*8192 = 20495523, B = 11805421330, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 11805421330 = 1 ∧ iter 132 106248791969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11805421330 ↔ P 106248791969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 2001179. -/
theorem cell12_meet : iter 68 11805421330 = iter 68 106248791969 := by
  decide +kernel
/-- Cell 13 at j = 2501: u = 3235 + 2501*16384 = 40979619, B = 23604260626, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 23604260626 = 1 ∧ iter 144 212438345633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23604260626 ↔ P 212438345633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 83360. -/
theorem cell13_meet : iter 72 23604260626 = iter 72 212438345633 := by
  decide +kernel
/-- Cell 14 at j = 2501: u = 11427 + 2501*32768 = 81964195, B = 47211376402, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 47211376402 = 1 ∧ iter 210 424902387617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47211376402 ↔ P 424902387617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 359727203. -/
theorem cell14_meet : iter 53 47211376402 = iter 53 424902387617 := by
  decide +kernel
/-- Cell 16 at j = 2501: u = 27811 + 2501*131072 = 327838883, B = 188835196690, arrivals 334/136. -/
theorem cell16_arrivals :
    iter 334 188835196690 = 1 ∧ iter 136 1699516770209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188835196690 ↔ P 1699516770209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 333, value 2. -/
theorem cell16_meet : iter 333 188835196690 = iter 333 1699516770209 := by
  decide +kernel
/-- Cell 17 at j = 2501: u = 224419 + 2501*262144 = 655846563, B = 377767620370, arrivals 167/205. -/
theorem cell17_arrivals :
    iter 167 377767620370 = 1 ∧ iter 205 3399908583329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377767620370 ↔ P 3399908583329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 377767620370 = iter 204 3399908583329 := by
  decide +kernel
/-- Cell 18 at j = 2501: u = 93347 + 2501*524288 = 1311337635, B = 755330477842, arrivals 168/157. -/
theorem cell18_arrivals :
    iter 168 755330477842 = 1 ∧ iter 157 6797974300577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755330477842 ↔ P 6797974300577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 755330477842 ≠ iter k 6797974300577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2501: u = 409824419 + 2501*452984832 = 1133324889251, B = 652795136208658, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 652795136208658 = 1 ∧ iter 273 5875156225877921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652795136208658 ↔ P 5875156225877921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 10782040259. -/
theorem cell28_meet : iter 46 652795136208658 = iter 46 5875156225877921 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2501: [1, 7, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5762962 ≠ iter k 51866657 ∧
    iter k 368807698 ≠ iter k 3319269281 ∧
    iter k 2950393618 ≠ iter k 26553542561 ∧
    iter k 5901283090 ≠ iter k 53111547809 ∧
    iter k 755330477842 ≠ iter k 6797974300577 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2501
