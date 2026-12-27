set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 725.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 725, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 725 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 725.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ725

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










/-- Cell 0 at j = 725: u = 0 + 725*2 = 1450, B = 835282, arrivals 115/77. -/
theorem cell0_arrivals :
    iter 115 835282 = 1 ∧ iter 77 7517537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835282 ↔ P 7517537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 835282 = iter 114 7517537 := by
  decide +kernel
/-- Cell 1 at j = 725: u = 1 + 725*4 = 2901, B = 1671058, arrivals 62/143. -/
theorem cell1_arrivals :
    iter 62 1671058 = 1 ∧ iter 143 15039521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1671058 ↔ P 15039521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1671058 ≠ iter k 15039521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 725: u = 7 + 725*8 = 5807, B = 3344914, arrivals 60/155. -/
theorem cell2_arrivals :
    iter 60 3344914 = 1 ∧ iter 155 30104225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3344914 ↔ P 30104225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3344914 ≠ iter k 30104225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 725: u = 11 + 725*16 = 11611, B = 6688018, arrivals 126/107. -/
theorem cell3_arrivals :
    iter 126 6688018 = 1 ∧ iter 107 60192161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6688018 ↔ P 60192161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6688018 ≠ iter k 60192161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 725: u = 19 + 725*32 = 23219, B = 13374226, arrivals 138/184. -/
theorem cell4_arrivals :
    iter 138 13374226 = 1 ∧ iter 184 120368033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13374226 ↔ P 120368033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 13374226 = iter 183 120368033 := by
  decide +kernel
/-- Cell 5 at j = 725: u = 3 + 725*64 = 46403, B = 26728210, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 26728210 = 1 ∧ iter 128 240553889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26728210 ↔ P 240553889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 692. -/
theorem cell5_meet : iter 104 26728210 = iter 104 240553889 := by
  decide +kernel
/-- Cell 6 at j = 725: u = 99 + 725*128 = 92899, B = 53509906, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 53509906 = 1 ∧ iter 186 481589153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53509906 ↔ P 481589153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 90, value 3449. -/
theorem cell6_meet : iter 90 53509906 = iter 90 481589153 := by
  decide +kernel
/-- Cell 7 at j = 725: u = 35 + 725*256 = 185635, B = 106925842, arrivals 160/187. -/
theorem cell7_arrivals :
    iter 160 106925842 = 1 ∧ iter 187 962332577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106925842 ↔ P 962332577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 106925842 ≠ iter k 962332577 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 725: u = 419 + 725*512 = 371619, B = 214052626, arrivals 188/112. -/
theorem cell8_arrivals :
    iter 188 214052626 = 1 ∧ iter 112 1926473633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214052626 ↔ P 1926473633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 187, value 2. -/
theorem cell8_meet : iter 187 214052626 = iter 187 1926473633 := by
  decide +kernel
/-- Cell 9 at j = 725: u = 675 + 725*1024 = 743075, B = 428011282, arrivals 86/86. -/
theorem cell9_arrivals :
    iter 86 428011282 = 1 ∧ iter 86 3852101537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428011282 ↔ P 3852101537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 9038558. -/
theorem cell9_meet : iter 23 428011282 = iter 23 3852101537 := by
  decide +kernel
/-- Cell 10 at j = 725: u = 163 + 725*2048 = 1484963, B = 855338770, arrivals 117/171. -/
theorem cell10_arrivals :
    iter 117 855338770 = 1 ∧ iter 171 7698048929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855338770 ↔ P 7698048929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 855338770 = iter 170 7698048929 := by
  decide +kernel
/-- Cell 11 at j = 725: u = 1187 + 725*4096 = 2970787, B = 1711173394, arrivals 153/183. -/
theorem cell11_arrivals :
    iter 153 1711173394 = 1 ∧ iter 183 15400560545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1711173394 ↔ P 15400560545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 1711173394 = iter 182 15400560545 := by
  decide +kernel
/-- Cell 12 at j = 725: u = 7331 + 725*8192 = 5946531, B = 3425201938, arrivals 135/154. -/
theorem cell12_arrivals :
    iter 135 3425201938 = 1 ∧ iter 154 30826817441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3425201938 ↔ P 30826817441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3425201938 ≠ iter k 30826817441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 725: u = 3235 + 725*16384 = 11881635, B = 6843821842, arrivals 147/155. -/
theorem cell13_arrivals :
    iter 147 6843821842 = 1 ∧ iter 155 61594396577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6843821842 ↔ P 61594396577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 6843821842 = iter 154 61594396577 := by
  decide +kernel
/-- Cell 14 at j = 725: u = 11427 + 725*32768 = 23768227, B = 13690498834, arrivals 156/202. -/
theorem cell14_arrivals :
    iter 156 13690498834 = 1 ∧ iter 202 123214489505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13690498834 ↔ P 123214489505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 13690498834 = iter 201 123214489505 := by
  decide +kernel
/-- Cell 16 at j = 725: u = 27811 + 725*131072 = 95055011, B = 54751686418, arrivals 150/139. -/
theorem cell16_arrivals :
    iter 150 54751686418 = 1 ∧ iter 139 492765177761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54751686418 ↔ P 492765177761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 54751686418 ≠ iter k 492765177761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 725: u = 224419 + 725*262144 = 190278819, B = 109600599826, arrivals 178/197. -/
theorem cell17_arrivals :
    iter 178 109600599826 = 1 ∧ iter 197 986405398433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109600599826 ↔ P 986405398433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 109600599826 ≠ iter k 986405398433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 725: u = 93347 + 725*524288 = 380202147, B = 218996436754, arrivals 171/198. -/
theorem cell18_arrivals :
    iter 171 218996436754 = 1 ∧ iter 198 1970967930785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218996436754 ↔ P 1970967930785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 218996436754 ≠ iter k 1970967930785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 725: u = 409824419 + 725*452984832 = 328823827619, B = 189402524708626, arrivals 203/187. -/
theorem cell28_arrivals :
    iter 203 189402524708626 = 1 ∧ iter 187 1704622722377633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189402524708626 ↔ P 1704622722377633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 2. -/
theorem cell28_meet : iter 202 189402524708626 = iter 202 1704622722377633 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 725: [1, 2, 3, 7, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1671058 ≠ iter k 15039521 ∧
    iter k 3344914 ≠ iter k 30104225 ∧
    iter k 6688018 ≠ iter k 60192161 ∧
    iter k 106925842 ≠ iter k 962332577 ∧
    iter k 3425201938 ≠ iter k 30826817441 ∧
    iter k 54751686418 ≠ iter k 492765177761 ∧
    iter k 109600599826 ≠ iter k 986405398433 ∧
    iter k 218996436754 ≠ iter k 1970967930785 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ725
