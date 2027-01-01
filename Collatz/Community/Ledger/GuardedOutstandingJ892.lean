set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 892.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 892, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 892 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 892.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ892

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










/-- Cell 0 at j = 892: u = 0 + 892*2 = 1784, B = 1027666, arrivals 128/90. -/
theorem cell0_arrivals :
    iter 128 1027666 = 1 ∧ iter 90 9248993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027666 ↔ P 9248993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 1027666 = iter 127 9248993 := by
  decide +kernel
/-- Cell 1 at j = 892: u = 1 + 892*4 = 3569, B = 2055826, arrivals 167/94. -/
theorem cell1_arrivals :
    iter 167 2055826 = 1 ∧ iter 94 18502433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2055826 ↔ P 18502433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2055826 ≠ iter k 18502433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 892: u = 7 + 892*8 = 7143, B = 4114450, arrivals 130/122. -/
theorem cell2_arrivals :
    iter 130 4114450 = 1 ∧ iter 122 37030049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4114450 ↔ P 37030049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 4114450 = iter 129 37030049 := by
  decide +kernel
/-- Cell 3 at j = 892: u = 11 + 892*16 = 14283, B = 8227090, arrivals 150/158. -/
theorem cell3_arrivals :
    iter 150 8227090 = 1 ∧ iter 158 74043809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8227090 ↔ P 74043809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 8227090 = iter 157 74043809 := by
  decide +kernel
/-- Cell 4 at j = 892: u = 19 + 892*32 = 28563, B = 16452370, arrivals 151/97. -/
theorem cell4_arrivals :
    iter 151 16452370 = 1 ∧ iter 97 148071329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16452370 ↔ P 148071329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 16452370 = iter 150 148071329 := by
  decide +kernel
/-- Cell 5 at j = 892: u = 3 + 892*64 = 57091, B = 32884498, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 32884498 = 1 ∧ iter 114 295960481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32884498 ↔ P 295960481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 8363. -/
theorem cell5_meet : iter 69 32884498 = iter 69 295960481 := by
  decide +kernel
/-- Cell 6 at j = 892: u = 99 + 892*128 = 114275, B = 65822482, arrivals 77/115. -/
theorem cell6_arrivals :
    iter 77 65822482 = 1 ∧ iter 115 592402337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65822482 ↔ P 592402337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 65822482 = iter 114 592402337 := by
  decide +kernel
/-- Cell 7 at j = 892: u = 35 + 892*256 = 228387, B = 131550994, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 131550994 = 1 ∧ iter 81 1183958945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131550994 ↔ P 1183958945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13169954. -/
theorem cell7_meet : iter 16 131550994 = iter 16 1183958945 := by
  decide +kernel
/-- Cell 8 at j = 892: u = 419 + 892*512 = 457123, B = 263302930, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 263302930 = 1 ∧ iter 131 2369726369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263302930 ↔ P 2369726369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 120238526. -/
theorem cell8_meet : iter 36 263302930 = iter 36 2369726369 := by
  decide +kernel
/-- Cell 9 at j = 892: u = 675 + 892*1024 = 914083, B = 526511890, arrivals 164/132. -/
theorem cell9_arrivals :
    iter 164 526511890 = 1 ∧ iter 132 4738607009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526511890 ↔ P 4738607009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 526511890 = iter 163 4738607009 := by
  decide +kernel
/-- Cell 10 at j = 892: u = 163 + 892*2048 = 1826979, B = 1052339986, arrivals 84/203. -/
theorem cell10_arrivals :
    iter 84 1052339986 = 1 ∧ iter 203 9471059873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052339986 ↔ P 9471059873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1052339986 ≠ iter k 9471059873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 892: u = 1187 + 892*4096 = 3654819, B = 2105175826, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 2105175826 = 1 ∧ iter 104 18946582433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2105175826 ↔ P 18946582433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 25006610. -/
theorem cell11_meet : iter 27 2105175826 = iter 27 18946582433 := by
  decide +kernel
/-- Cell 12 at j = 892: u = 7331 + 892*8192 = 7314595, B = 4213206802, arrivals 140/151. -/
theorem cell12_arrivals :
    iter 140 4213206802 = 1 ∧ iter 151 37918861217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4213206802 ↔ P 37918861217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4213206802 ≠ iter k 37918861217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 892: u = 3235 + 892*16384 = 14617763, B = 8419831570, arrivals 136/179. -/
theorem cell13_arrivals :
    iter 136 8419831570 = 1 ∧ iter 179 75778484129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8419831570 ↔ P 75778484129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8419831570 ≠ iter k 75778484129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 892: u = 11427 + 892*32768 = 29240483, B = 16842518290, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 16842518290 = 1 ∧ iter 104 151582664609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16842518290 ↔ P 151582664609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 126604316. -/
theorem cell14_meet : iter 34 16842518290 = iter 34 151582664609 := by
  decide +kernel
/-- Cell 16 at j = 892: u = 27811 + 892*131072 = 116944035, B = 67359764242, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 67359764242 = 1 ∧ iter 182 606237878177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67359764242 ↔ P 606237878177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 506339768. -/
theorem cell16_meet : iter 34 67359764242 = iter 34 606237878177 := by
  decide +kernel
/-- Cell 17 at j = 892: u = 224419 + 892*262144 = 234056867, B = 134816755474, arrivals 183/313. -/
theorem cell17_arrivals :
    iter 183 134816755474 = 1 ∧ iter 313 1213350799265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134816755474 ↔ P 1213350799265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 312, value 2. -/
theorem cell17_meet : iter 312 134816755474 = iter 312 1213350799265 := by
  decide +kernel
/-- Cell 18 at j = 892: u = 93347 + 892*524288 = 467758243, B = 269428748050, arrivals 157/141. -/
theorem cell18_arrivals :
    iter 157 269428748050 = 1 ∧ iter 141 2424858732449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269428748050 ↔ P 2424858732449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 269428748050 = iter 156 2424858732449 := by
  decide +kernel
/-- Cell 28 at j = 892: u = 409824419 + 892*452984832 = 404472294563, B = 232976041668370, arrivals 162/246. -/
theorem cell28_arrivals :
    iter 162 232976041668370 = 1 ∧ iter 246 2096784375015329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232976041668370 ↔ P 2096784375015329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 232976041668370 = iter 245 2096784375015329 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 892: [1, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2055826 ≠ iter k 18502433 ∧
    iter k 1052339986 ≠ iter k 9471059873 ∧
    iter k 4213206802 ≠ iter k 37918861217 ∧
    iter k 8419831570 ≠ iter k 75778484129 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ892
