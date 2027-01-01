set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2677.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2677, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2677 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2677.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2677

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










/-- Cell 0 at j = 2677: u = 0 + 2677*2 = 5354, B = 3083986, arrivals 155/93. -/
theorem cell0_arrivals :
    iter 155 3083986 = 1 ∧ iter 93 27755873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3083986 ↔ P 27755873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3083986 = iter 154 27755873 := by
  decide +kernel
/-- Cell 1 at j = 2677: u = 1 + 2677*4 = 10709, B = 6168466, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 6168466 = 1 ∧ iter 94 55516193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6168466 ↔ P 55516193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 497. -/
theorem cell1_meet : iter 77 6168466 = iter 77 55516193 := by
  decide +kernel
/-- Cell 2 at j = 2677: u = 7 + 2677*8 = 21423, B = 12339730, arrivals 157/130. -/
theorem cell2_arrivals :
    iter 157 12339730 = 1 ∧ iter 130 111057569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12339730 ↔ P 111057569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12339730 ≠ iter k 111057569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2677: u = 11 + 2677*16 = 42843, B = 24677650, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 24677650 = 1 ∧ iter 96 222098849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24677650 ↔ P 222098849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 2226008. -/
theorem cell3_meet : iter 32 24677650 = iter 32 222098849 := by
  decide +kernel
/-- Cell 4 at j = 2677: u = 19 + 2677*32 = 85683, B = 49353490, arrivals 78/97. -/
theorem cell4_arrivals :
    iter 78 49353490 = 1 ∧ iter 97 444181409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49353490 ↔ P 444181409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49353490 ≠ iter k 444181409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2677: u = 3 + 2677*64 = 171331, B = 98686738, arrivals 98/128. -/
theorem cell5_arrivals :
    iter 98 98686738 = 1 ∧ iter 128 888180641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98686738 ↔ P 888180641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 98686738 = iter 127 888180641 := by
  decide +kernel
/-- Cell 6 at j = 2677: u = 99 + 2677*128 = 342755, B = 197426962, arrivals 99/153. -/
theorem cell6_arrivals :
    iter 99 197426962 = 1 ∧ iter 153 1776842657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197426962 ↔ P 1776842657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 152, value 2. -/
theorem cell6_meet : iter 152 197426962 = iter 152 1776842657 := by
  decide +kernel
/-- Cell 7 at j = 2677: u = 35 + 2677*256 = 685347, B = 394759954, arrivals 146/100. -/
theorem cell7_arrivals :
    iter 146 394759954 = 1 ∧ iter 100 3552839585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394759954 ↔ P 3552839585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 145, value 2. -/
theorem cell7_meet : iter 145 394759954 = iter 145 3552839585 := by
  decide +kernel
/-- Cell 8 at j = 2677: u = 419 + 2677*512 = 1371043, B = 789720850, arrivals 163/101. -/
theorem cell8_arrivals :
    iter 163 789720850 = 1 ∧ iter 101 7107487649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789720850 ↔ P 7107487649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 789720850 = iter 162 7107487649 := by
  decide +kernel
/-- Cell 9 at j = 2677: u = 675 + 2677*1024 = 2741923, B = 1579347730, arrivals 164/175. -/
theorem cell9_arrivals :
    iter 164 1579347730 = 1 ∧ iter 175 14214129569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1579347730 ↔ P 14214129569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1579347730 ≠ iter k 14214129569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2677: u = 163 + 2677*2048 = 5482659, B = 3158011666, arrivals 176/176. -/
theorem cell10_arrivals :
    iter 176 3158011666 = 1 ∧ iter 176 28422104993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3158011666 ↔ P 28422104993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 70, value 1204490. -/
theorem cell10_meet : iter 70 3158011666 = iter 70 28422104993 := by
  decide +kernel
/-- Cell 11 at j = 2677: u = 1187 + 2677*4096 = 10966179, B = 6316519186, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 6316519186 = 1 ∧ iter 177 56848672673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6316519186 ↔ P 56848672673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 35732. -/
theorem cell11_meet : iter 84 6316519186 = iter 84 56848672673 := by
  decide +kernel
/-- Cell 12 at j = 2677: u = 7331 + 2677*8192 = 21937315, B = 12635893522, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 12635893522 = 1 ∧ iter 159 113723041697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12635893522 ↔ P 113723041697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 13403. -/
theorem cell12_meet : iter 88 12635893522 = iter 88 113723041697 := by
  decide +kernel
/-- Cell 13 at j = 2677: u = 3235 + 2677*16384 = 43863203, B = 25265205010, arrivals 106/106. -/
theorem cell13_arrivals :
    iter 106 25265205010 = 1 ∧ iter 106 227386845089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25265205010 ↔ P 227386845089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 3530. -/
theorem cell13_meet : iter 83 25265205010 = iter 83 227386845089 := by
  decide +kernel
/-- Cell 14 at j = 2677: u = 11427 + 2677*32768 = 87731363, B = 50533265170, arrivals 137/207. -/
theorem cell14_arrivals :
    iter 137 50533265170 = 1 ∧ iter 207 454799386529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50533265170 ↔ P 454799386529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 50533265170 = iter 206 454799386529 := by
  decide +kernel
/-- Cell 16 at j = 2677: u = 27811 + 2677*131072 = 350907555, B = 202122751762, arrivals 109/182. -/
theorem cell16_arrivals :
    iter 109 202122751762 = 1 ∧ iter 182 1819104765857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202122751762 ↔ P 1819104765857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 202122751762 ≠ iter k 1819104765857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2677: u = 224419 + 2677*262144 = 701983907, B = 404342730514, arrivals 145/164. -/
theorem cell17_arrivals :
    iter 145 404342730514 = 1 ∧ iter 164 3639084574625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404342730514 ↔ P 3639084574625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 404342730514 ≠ iter k 3639084574625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2677: u = 93347 + 2677*524288 = 1403612323, B = 808480698130, arrivals 165/238. -/
theorem cell18_arrivals :
    iter 165 808480698130 = 1 ∧ iter 238 7276326283169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808480698130 ↔ P 7276326283169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 808480698130 ≠ iter k 7276326283169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2677: u = 409824419 + 2677*452984832 = 1213050219683, B = 698716926537490, arrivals 146/338. -/
theorem cell28_arrivals :
    iter 146 698716926537490 = 1 ∧ iter 338 6288452338837409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698716926537490 ↔ P 6288452338837409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 337, value 2. -/
theorem cell28_meet : iter 337 698716926537490 = iter 337 6288452338837409 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2677: [2, 4, 9, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12339730 ≠ iter k 111057569 ∧
    iter k 49353490 ≠ iter k 444181409 ∧
    iter k 1579347730 ≠ iter k 14214129569 ∧
    iter k 202122751762 ≠ iter k 1819104765857 ∧
    iter k 404342730514 ≠ iter k 3639084574625 ∧
    iter k 808480698130 ≠ iter k 7276326283169 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2677
