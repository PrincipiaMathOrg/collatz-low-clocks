set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 358.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 358, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 358 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 358.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ358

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










/-- Cell 0 at j = 358: u = 0 + 358*2 = 716, B = 412498, arrivals 133/198. -/
theorem cell0_arrivals :
    iter 133 412498 = 1 ∧ iter 198 3712481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412498 ↔ P 3712481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 412498 ≠ iter k 3712481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 358: u = 1 + 358*4 = 1433, B = 825490, arrivals 96/153. -/
theorem cell1_arrivals :
    iter 96 825490 = 1 ∧ iter 153 7429409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825490 ↔ P 7429409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 825490 ≠ iter k 7429409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 358: u = 7 + 358*8 = 2871, B = 1653778, arrivals 108/154. -/
theorem cell2_arrivals :
    iter 108 1653778 = 1 ∧ iter 154 14884001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1653778 ↔ P 14884001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 1653778 = iter 153 14884001 := by
  decide +kernel
/-- Cell 3 at j = 358: u = 11 + 358*16 = 5739, B = 3305746, arrivals 117/209. -/
theorem cell3_arrivals :
    iter 117 3305746 = 1 ∧ iter 209 29751713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3305746 ↔ P 29751713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 3305746 = iter 208 29751713 := by
  decide +kernel
/-- Cell 4 at j = 358: u = 19 + 358*32 = 11475, B = 6609682, arrivals 137/202. -/
theorem cell4_arrivals :
    iter 137 6609682 = 1 ∧ iter 202 59487137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6609682 ↔ P 59487137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6609682 ≠ iter k 59487137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 358: u = 3 + 358*64 = 22915, B = 13199122, arrivals 157/100. -/
theorem cell5_arrivals :
    iter 157 13199122 = 1 ∧ iter 100 118792097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13199122 ↔ P 118792097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13199122 ≠ iter k 118792097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 358: u = 99 + 358*128 = 45923, B = 26451730, arrivals 120/101. -/
theorem cell6_arrivals :
    iter 120 26451730 = 1 ∧ iter 101 238065569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26451730 ↔ P 238065569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 26451730 ≠ iter k 238065569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 358: u = 35 + 358*256 = 91683, B = 52809490, arrivals 159/64. -/
theorem cell7_arrivals :
    iter 159 52809490 = 1 ∧ iter 64 475285409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52809490 ↔ P 475285409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 52809490 ≠ iter k 475285409 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 358: u = 419 + 358*512 = 183715, B = 105819922, arrivals 114/103. -/
theorem cell8_arrivals :
    iter 114 105819922 = 1 ∧ iter 103 952379297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105819922 ↔ P 952379297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 105819922 ≠ iter k 952379297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 358: u = 675 + 358*1024 = 367267, B = 211545874, arrivals 104/207. -/
theorem cell9_arrivals :
    iter 104 211545874 = 1 ∧ iter 207 1903912865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211545874 ↔ P 1903912865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 211545874 ≠ iter k 1903912865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 358: u = 163 + 358*2048 = 733347, B = 422407954, arrivals 143/135. -/
theorem cell10_arrivals :
    iter 143 422407954 = 1 ∧ iter 135 3801671585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422407954 ↔ P 3801671585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 422407954 = iter 142 3801671585 := by
  decide +kernel
/-- Cell 11 at j = 358: u = 1187 + 358*4096 = 1467555, B = 845311762, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 845311762 = 1 ∧ iter 163 7607805857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845311762 ↔ P 7607805857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 3359. -/
theorem cell11_meet : iter 75 845311762 = iter 75 7607805857 := by
  decide +kernel
/-- Cell 12 at j = 358: u = 7331 + 358*8192 = 2940067, B = 1693478674, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 1693478674 = 1 ∧ iter 164 15241308065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1693478674 ↔ P 15241308065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 74, value 13457. -/
theorem cell12_meet : iter 74 1693478674 = iter 74 15241308065 := by
  decide +kernel
/-- Cell 13 at j = 358: u = 3235 + 358*16384 = 5868707, B = 3380375314, arrivals 108/146. -/
theorem cell13_arrivals :
    iter 108 3380375314 = 1 ∧ iter 146 30423377825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3380375314 ↔ P 30423377825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 3380375314 = iter 145 30423377825 := by
  decide +kernel
/-- Cell 14 at j = 358: u = 11427 + 358*32768 = 11742371, B = 6763605778, arrivals 231/193. -/
theorem cell14_arrivals :
    iter 231 6763605778 = 1 ∧ iter 193 60872452001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6763605778 ↔ P 60872452001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 6763605778 = iter 230 60872452001 := by
  decide +kernel
/-- Cell 16 at j = 358: u = 27811 + 358*131072 = 46951587, B = 27044114194, arrivals 95/95. -/
theorem cell16_arrivals :
    iter 95 27044114194 = 1 ∧ iter 95 243397027745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27044114194 ↔ P 243397027745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 3980. -/
theorem cell16_meet : iter 75 27044114194 = iter 75 243397027745 := by
  decide +kernel
/-- Cell 17 at j = 358: u = 224419 + 358*262144 = 94071971, B = 54185455378, arrivals 131/272. -/
theorem cell17_arrivals :
    iter 131 54185455378 = 1 ∧ iter 272 487669098401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54185455378 ↔ P 487669098401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 54185455378 ≠ iter k 487669098401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 358: u = 93347 + 358*524288 = 187788451, B = 108166147858, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 108166147858 = 1 ∧ iter 143 973495330721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108166147858 ↔ P 973495330721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 1154. -/
theorem cell18_meet : iter 120 108166147858 = iter 120 973495330721 := by
  decide +kernel
/-- Cell 28 at j = 358: u = 409824419 + 358*452984832 = 162578394275, B = 93645155102482, arrivals 121/232. -/
theorem cell28_arrivals :
    iter 121 93645155102482 = 1 ∧ iter 232 842806395922337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93645155102482 ↔ P 842806395922337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 93645155102482 ≠ iter k 842806395922337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 358: [0, 1, 4, 5, 6, 7, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 412498 ≠ iter k 3712481 ∧
    iter k 825490 ≠ iter k 7429409 ∧
    iter k 6609682 ≠ iter k 59487137 ∧
    iter k 13199122 ≠ iter k 118792097 ∧
    iter k 26451730 ≠ iter k 238065569 ∧
    iter k 52809490 ≠ iter k 475285409 ∧
    iter k 105819922 ≠ iter k 952379297 ∧
    iter k 211545874 ≠ iter k 1903912865 ∧
    iter k 54185455378 ≠ iter k 487669098401 ∧
    iter k 93645155102482 ≠ iter k 842806395922337 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ358
