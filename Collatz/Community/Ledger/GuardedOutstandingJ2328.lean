set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2328.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2328, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2328 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2328.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2328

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










/-- Cell 0 at j = 2328: u = 0 + 2328*2 = 4656, B = 2681938, arrivals 112/104. -/
theorem cell0_arrivals :
    iter 112 2681938 = 1 ∧ iter 104 24137441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2681938 ↔ P 24137441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2681938 = iter 111 24137441 := by
  decide +kernel
/-- Cell 1 at j = 2328: u = 1 + 2328*4 = 9313, B = 5364370, arrivals 113/94. -/
theorem cell1_arrivals :
    iter 113 5364370 = 1 ∧ iter 94 48279329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5364370 ↔ P 48279329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5364370 ≠ iter k 48279329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2328: u = 7 + 2328*8 = 18631, B = 10731538, arrivals 95/152. -/
theorem cell2_arrivals :
    iter 95 10731538 = 1 ∧ iter 152 96583841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10731538 ↔ P 96583841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10731538 ≠ iter k 96583841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2328: u = 11 + 2328*16 = 37259, B = 21461266, arrivals 99/153. -/
theorem cell3_arrivals :
    iter 99 21461266 = 1 ∧ iter 153 193151393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21461266 ↔ P 193151393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 21461266 = iter 152 193151393 := by
  decide +kernel
/-- Cell 4 at j = 2328: u = 19 + 2328*32 = 74515, B = 42920722, arrivals 173/173. -/
theorem cell4_arrivals :
    iter 173 42920722 = 1 ∧ iter 173 386286497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42920722 ↔ P 386286497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 3625526. -/
theorem cell4_meet : iter 21 42920722 = iter 21 386286497 := by
  decide +kernel
/-- Cell 5 at j = 2328: u = 3 + 2328*64 = 148995, B = 85821202, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 85821202 = 1 ∧ iter 120 772390817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85821202 ↔ P 772390817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 16311017. -/
theorem cell5_meet : iter 23 85821202 = iter 23 772390817 := by
  decide +kernel
/-- Cell 6 at j = 2328: u = 99 + 2328*128 = 298083, B = 171695890, arrivals 118/102. -/
theorem cell6_arrivals :
    iter 118 171695890 = 1 ∧ iter 102 1545263009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171695890 ↔ P 1545263009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 171695890 = iter 117 1545263009 := by
  decide +kernel
/-- Cell 7 at j = 2328: u = 35 + 2328*256 = 596003, B = 343297810, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 343297810 = 1 ∧ iter 119 3089680289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343297810 ↔ P 3089680289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34368545. -/
theorem cell7_meet : iter 16 343297810 = iter 16 3089680289 := by
  decide +kernel
/-- Cell 8 at j = 2328: u = 419 + 2328*512 = 1192355, B = 686796562, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 686796562 = 1 ∧ iter 185 6181169057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686796562 ↔ P 6181169057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 51567905. -/
theorem cell8_meet : iter 18 686796562 = iter 18 6181169057 := by
  decide +kernel
/-- Cell 9 at j = 2328: u = 675 + 2328*1024 = 2384547, B = 1373499154, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1373499154 = 1 ∧ iter 105 12361492385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1373499154 ↔ P 12361492385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 21753722. -/
theorem cell9_meet : iter 25 1373499154 = iter 25 12361492385 := by
  decide +kernel
/-- Cell 10 at j = 2328: u = 163 + 2328*2048 = 4767907, B = 2746314514, arrivals 106/160. -/
theorem cell10_arrivals :
    iter 106 2746314514 = 1 ∧ iter 160 24716830625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2746314514 ↔ P 24716830625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2746314514 = iter 159 24716830625 := by
  decide +kernel
/-- Cell 11 at j = 2328: u = 1187 + 2328*4096 = 9536675, B = 5493124882, arrivals 77/107. -/
theorem cell11_arrivals :
    iter 77 5493124882 = 1 ∧ iter 107 49438123937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5493124882 ↔ P 49438123937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 106, value 2. -/
theorem cell11_meet : iter 106 5493124882 = iter 106 49438123937 := by
  decide +kernel
/-- Cell 12 at j = 2328: u = 7331 + 2328*8192 = 19078307, B = 10989104914, arrivals 181/124. -/
theorem cell12_arrivals :
    iter 181 10989104914 = 1 ∧ iter 124 98901944225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10989104914 ↔ P 98901944225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10989104914 ≠ iter k 98901944225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2328: u = 3235 + 2328*16384 = 38145187, B = 21971627794, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21971627794 = 1 ∧ iter 163 197744650145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21971627794 ↔ P 197744650145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 38. -/
theorem cell13_meet : iter 148 21971627794 = iter 148 197744650145 := by
  decide +kernel
/-- Cell 14 at j = 2328: u = 11427 + 2328*32768 = 76295331, B = 43946110738, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 43946110738 = 1 ∧ iter 164 395514996641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43946110738 ↔ P 395514996641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 544385. -/
theorem cell14_meet : iter 48 43946110738 = iter 48 395514996641 := by
  decide +kernel
/-- Cell 16 at j = 2328: u = 27811 + 2328*131072 = 305163427, B = 175774134034, arrivals 193/96. -/
theorem cell16_arrivals :
    iter 193 175774134034 = 1 ∧ iter 96 1581967206305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175774134034 ↔ P 1581967206305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 175774134034 ≠ iter k 1581967206305 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2328: u = 224419 + 2328*262144 = 610495651, B = 351645495058, arrivals 129/167. -/
theorem cell17_arrivals :
    iter 129 351645495058 = 1 ∧ iter 167 3164809455521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351645495058 ↔ P 3164809455521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 351645495058 = iter 166 3164809455521 := by
  decide +kernel
/-- Cell 18 at j = 2328: u = 93347 + 2328*524288 = 1220635811, B = 703086227218, arrivals 168/309. -/
theorem cell18_arrivals :
    iter 168 703086227218 = 1 ∧ iter 309 6327776044961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703086227218 ↔ P 6327776044961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 703086227218 ≠ iter k 6327776044961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2328: u = 409824419 + 2328*452984832 = 1054958513315, B = 607656103669522, arrivals 138/238. -/
theorem cell28_arrivals :
    iter 138 607656103669522 = 1 ∧ iter 238 5468904933025697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607656103669522 ↔ P 5468904933025697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 607656103669522 = iter 237 5468904933025697 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2328: [1, 2, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5364370 ≠ iter k 48279329 ∧
    iter k 10731538 ≠ iter k 96583841 ∧
    iter k 10989104914 ≠ iter k 98901944225 ∧
    iter k 175774134034 ≠ iter k 1581967206305 ∧
    iter k 703086227218 ≠ iter k 6327776044961 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2328
