set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1467.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1467, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1467 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1467.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1467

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










/-- Cell 0 at j = 1467: u = 0 + 1467*2 = 2934, B = 1690066, arrivals 124/162. -/
theorem cell0_arrivals :
    iter 124 1690066 = 1 ∧ iter 162 15210593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1690066 ↔ P 15210593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 1690066 = iter 161 15210593 := by
  decide +kernel
/-- Cell 1 at j = 1467: u = 1 + 1467*4 = 5869, B = 3380626, arrivals 60/106. -/
theorem cell1_arrivals :
    iter 60 3380626 = 1 ∧ iter 106 30425633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3380626 ↔ P 30425633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3380626 = iter 105 30425633 := by
  decide +kernel
/-- Cell 2 at j = 1467: u = 7 + 1467*8 = 11743, B = 6764050, arrivals 75/107. -/
theorem cell2_arrivals :
    iter 75 6764050 = 1 ∧ iter 107 60876449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6764050 ↔ P 60876449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 6764050 = iter 106 60876449 := by
  decide +kernel
/-- Cell 3 at j = 1467: u = 11 + 1467*16 = 23483, B = 13526290, arrivals 81/76. -/
theorem cell3_arrivals :
    iter 81 13526290 = 1 ∧ iter 76 121736609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13526290 ↔ P 121736609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13526290 ≠ iter k 121736609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1467: u = 19 + 1467*32 = 46963, B = 27050770, arrivals 109/185. -/
theorem cell4_arrivals :
    iter 109 27050770 = 1 ∧ iter 185 243456929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27050770 ↔ P 243456929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 184, value 2. -/
theorem cell4_meet : iter 184 27050770 = iter 184 243456929 := by
  decide +kernel
/-- Cell 5 at j = 1467: u = 3 + 1467*64 = 93891, B = 54081298, arrivals 167/129. -/
theorem cell5_arrivals :
    iter 167 54081298 = 1 ∧ iter 129 486731681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54081298 ↔ P 486731681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 54081298 = iter 166 486731681 := by
  decide +kernel
/-- Cell 6 at j = 1467: u = 99 + 1467*128 = 187875, B = 108216082, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 108216082 = 1 ∧ iter 168 973944737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108216082 ↔ P 973944737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 23138264. -/
theorem cell6_meet : iter 26 108216082 = iter 26 973944737 := by
  decide +kernel
/-- Cell 7 at j = 1467: u = 35 + 1467*256 = 375587, B = 216338194, arrivals 169/96. -/
theorem cell7_arrivals :
    iter 169 216338194 = 1 ∧ iter 96 1947043745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216338194 ↔ P 1947043745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 216338194 ≠ iter k 1947043745 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1467: u = 419 + 1467*512 = 751523, B = 432877330, arrivals 170/135. -/
theorem cell8_arrivals :
    iter 170 432877330 = 1 ∧ iter 135 3895895969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432877330 ↔ P 3895895969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 432877330 ≠ iter k 3895895969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1467: u = 675 + 1467*1024 = 1502883, B = 865660690, arrivals 82/82. -/
theorem cell9_arrivals :
    iter 82 865660690 = 1 ∧ iter 82 7790946209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865660690 ↔ P 7790946209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 542261. -/
theorem cell9_meet : iter 36 865660690 = iter 36 7790946209 := by
  decide +kernel
/-- Cell 10 at j = 1467: u = 163 + 1467*2048 = 3004579, B = 1730637586, arrivals 99/107. -/
theorem cell10_arrivals :
    iter 99 1730637586 = 1 ∧ iter 107 15575738273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1730637586 ↔ P 15575738273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 2. -/
theorem cell10_meet : iter 106 1730637586 = iter 106 15575738273 := by
  decide +kernel
/-- Cell 11 at j = 1467: u = 1187 + 1467*4096 = 6010019, B = 3461771026, arrivals 84/154. -/
theorem cell11_arrivals :
    iter 84 3461771026 = 1 ∧ iter 154 31155939233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3461771026 ↔ P 31155939233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 3461771026 = iter 153 31155939233 := by
  decide +kernel
/-- Cell 12 at j = 1467: u = 7331 + 1467*8192 = 12024995, B = 6926397202, arrivals 174/201. -/
theorem cell12_arrivals :
    iter 174 6926397202 = 1 ∧ iter 201 62337574817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6926397202 ↔ P 62337574817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6926397202 ≠ iter k 62337574817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1467: u = 3235 + 1467*16384 = 24038563, B = 13846212370, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 13846212370 = 1 ∧ iter 140 124615911329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13846212370 ↔ P 124615911329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 166718027. -/
theorem cell13_meet : iter 46 13846212370 = iter 46 124615911329 := by
  decide +kernel
/-- Cell 14 at j = 1467: u = 11427 + 1467*32768 = 48082083, B = 27695279890, arrivals 157/103. -/
theorem cell14_arrivals :
    iter 157 27695279890 = 1 ∧ iter 103 249257519009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27695279890 ↔ P 249257519009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 27695279890 = iter 156 249257519009 := by
  decide +kernel
/-- Cell 16 at j = 1467: u = 27811 + 1467*131072 = 192310435, B = 110770810642, arrivals 78/78. -/
theorem cell16_arrivals :
    iter 78 110770810642 = 1 ∧ iter 78 996937295777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110770810642 ↔ P 996937295777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 219300950. -/
theorem cell16_meet : iter 28 110770810642 = iter 28 996937295777 := by
  decide +kernel
/-- Cell 17 at j = 1467: u = 224419 + 1467*262144 = 384789667, B = 221638848274, arrivals 187/198. -/
theorem cell17_arrivals :
    iter 187 221638848274 = 1 ∧ iter 198 1994749634465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221638848274 ↔ P 1994749634465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 221638848274 ≠ iter k 1994749634465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1467: u = 93347 + 1467*524288 = 769223843, B = 443072933650, arrivals 180/142. -/
theorem cell18_arrivals :
    iter 180 443072933650 = 1 ∧ iter 142 3987656402849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443072933650 ↔ P 3987656402849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 443072933650 = iter 179 3987656402849 := by
  decide +kernel
/-- Cell 28 at j = 1467: u = 409824419 + 1467*452984832 = 664938572963, B = 383004618026770, arrivals 212/212. -/
theorem cell28_arrivals :
    iter 212 383004618026770 = 1 ∧ iter 212 3447041562240929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383004618026770 ↔ P 3447041562240929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 22799255078. -/
theorem cell28_meet : iter 60 383004618026770 = iter 60 3447041562240929 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1467: [3, 7, 8, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13526290 ≠ iter k 121736609 ∧
    iter k 216338194 ≠ iter k 1947043745 ∧
    iter k 432877330 ≠ iter k 3895895969 ∧
    iter k 6926397202 ≠ iter k 62337574817 ∧
    iter k 221638848274 ≠ iter k 1994749634465 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1467
