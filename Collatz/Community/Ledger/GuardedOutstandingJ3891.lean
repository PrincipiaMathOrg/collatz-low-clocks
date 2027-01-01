set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3891.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3891, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3891 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3891.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3891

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










/-- Cell 0 at j = 3891: u = 0 + 3891*2 = 7782, B = 4482514, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 4482514 = 1 ∧ iter 138 40342625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4482514 ↔ P 40342625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 851939. -/
theorem cell0_meet : iter 23 4482514 = iter 23 40342625 := by
  decide +kernel
/-- Cell 1 at j = 3891: u = 1 + 3891*4 = 15565, B = 8965522, arrivals 93/120. -/
theorem cell1_arrivals :
    iter 93 8965522 = 1 ∧ iter 120 80689697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8965522 ↔ P 80689697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8965522 ≠ iter k 80689697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3891: u = 7 + 3891*8 = 31135, B = 17933842, arrivals 186/83. -/
theorem cell2_arrivals :
    iter 186 17933842 = 1 ∧ iter 83 161404577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17933842 ↔ P 161404577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17933842 ≠ iter k 161404577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3891: u = 11 + 3891*16 = 62267, B = 35865874, arrivals 233/187. -/
theorem cell3_arrivals :
    iter 233 35865874 = 1 ∧ iter 187 322792865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35865874 ↔ P 322792865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 232, value 2. -/
theorem cell3_meet : iter 232 35865874 = iter 232 322792865 := by
  decide +kernel
/-- Cell 4 at j = 3891: u = 19 + 3891*32 = 124531, B = 71729938, arrivals 169/150. -/
theorem cell4_arrivals :
    iter 169 71729938 = 1 ∧ iter 150 645569441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71729938 ↔ P 645569441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71729938 ≠ iter k 645569441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3891: u = 3 + 3891*64 = 249027, B = 143439634, arrivals 151/197. -/
theorem cell5_arrivals :
    iter 151 143439634 = 1 ∧ iter 197 1290956705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143439634 ↔ P 1290956705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 143439634 = iter 196 1290956705 := by
  decide +kernel
/-- Cell 6 at j = 3891: u = 99 + 3891*128 = 498147, B = 286932754, arrivals 106/171. -/
theorem cell6_arrivals :
    iter 106 286932754 = 1 ∧ iter 171 2582394785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286932754 ↔ P 2582394785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 286932754 ≠ iter k 2582394785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3891: u = 35 + 3891*256 = 996131, B = 573771538, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 573771538 = 1 ∧ iter 153 5163943841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573771538 ↔ P 5163943841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 193866554. -/
theorem cell7_meet : iter 19 573771538 = iter 19 5163943841 := by
  decide +kernel
/-- Cell 8 at j = 3891: u = 419 + 3891*512 = 1992611, B = 1147744018, arrivals 173/184. -/
theorem cell8_arrivals :
    iter 173 1147744018 = 1 ∧ iter 184 10329696161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147744018 ↔ P 10329696161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1147744018 ≠ iter k 10329696161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3891: u = 675 + 3891*1024 = 3985059, B = 2295394066, arrivals 90/120. -/
theorem cell9_arrivals :
    iter 90 2295394066 = 1 ∧ iter 120 20658546593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2295394066 ↔ P 20658546593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 2295394066 = iter 119 20658546593 := by
  decide +kernel
/-- Cell 10 at j = 3891: u = 163 + 3891*2048 = 7968931, B = 4590104338, arrivals 91/156. -/
theorem cell10_arrivals :
    iter 91 4590104338 = 1 ∧ iter 156 41310939041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4590104338 ↔ P 41310939041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4590104338 ≠ iter k 41310939041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3891: u = 1187 + 3891*4096 = 15938723, B = 9180704530, arrivals 233/233. -/
theorem cell11_arrivals :
    iter 233 9180704530 = 1 ∧ iter 233 82626340769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9180704530 ↔ P 82626340769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 984818. -/
theorem cell11_meet : iter 75 9180704530 = iter 75 82626340769 := by
  decide +kernel
/-- Cell 12 at j = 3891: u = 7331 + 3891*8192 = 31882403, B = 18364264210, arrivals 177/196. -/
theorem cell12_arrivals :
    iter 177 18364264210 = 1 ∧ iter 196 165278377889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18364264210 ↔ P 165278377889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18364264210 ≠ iter k 165278377889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3891: u = 3235 + 3891*16384 = 63753379, B = 36721946386, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 36721946386 = 1 ∧ iter 124 330497517473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36721946386 ↔ P 330497517473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 11658458. -/
theorem cell13_meet : iter 56 36721946386 = iter 56 330497517473 := by
  decide +kernel
/-- Cell 14 at j = 3891: u = 11427 + 3891*32768 = 127511715, B = 73446747922, arrivals 236/244. -/
theorem cell14_arrivals :
    iter 236 73446747922 = 1 ∧ iter 244 661020731297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73446747922 ↔ P 661020731297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 73446747922 = iter 243 661020731297 := by
  decide +kernel
/-- Cell 16 at j = 3891: u = 27811 + 3891*131072 = 510028963, B = 293776682770, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 293776682770 = 1 ∧ iter 154 2643990144929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293776682770 ↔ P 2643990144929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 2944404938. -/
theorem cell16_meet : iter 32 293776682770 = iter 32 2643990144929 := by
  decide +kernel
/-- Cell 17 at j = 3891: u = 224419 + 3891*262144 = 1020226723, B = 587650592530, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 587650592530 = 1 ∧ iter 155 5288855332769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587650592530 ↔ P 5288855332769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 39, value 414125462. -/
theorem cell17_meet : iter 39 587650592530 = iter 39 5288855332769 := by
  decide +kernel
/-- Cell 18 at j = 3891: u = 93347 + 3891*524288 = 2040097955, B = 1175096422162, arrivals 156/129. -/
theorem cell18_arrivals :
    iter 156 1175096422162 = 1 ∧ iter 129 10575867799457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175096422162 ↔ P 10575867799457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1175096422162 ≠ iter k 10575867799457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3891: u = 409824419 + 3891*452984832 = 1762973805731, B = 1015472912101138, arrivals 264/253. -/
theorem cell28_arrivals :
    iter 264 1015472912101138 = 1 ∧ iter 253 9139256208910241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015472912101138 ↔ P 9139256208910241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1015472912101138 ≠ iter k 9139256208910241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3891: [1, 2, 4, 6, 8, 10, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8965522 ≠ iter k 80689697 ∧
    iter k 17933842 ≠ iter k 161404577 ∧
    iter k 71729938 ≠ iter k 645569441 ∧
    iter k 286932754 ≠ iter k 2582394785 ∧
    iter k 1147744018 ≠ iter k 10329696161 ∧
    iter k 4590104338 ≠ iter k 41310939041 ∧
    iter k 18364264210 ≠ iter k 165278377889 ∧
    iter k 1175096422162 ≠ iter k 10575867799457 ∧
    iter k 1015472912101138 ≠ iter k 9139256208910241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3891
