set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1558.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1558, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1558 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1558.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1558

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










/-- Cell 0 at j = 1558: u = 0 + 1558*2 = 3116, B = 1794898, arrivals 105/216. -/
theorem cell0_arrivals :
    iter 105 1794898 = 1 ∧ iter 216 16154081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1794898 ↔ P 16154081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1794898 ≠ iter k 16154081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1558: u = 1 + 1558*4 = 6233, B = 3590290, arrivals 106/106. -/
theorem cell1_arrivals :
    iter 106 3590290 = 1 ∧ iter 106 32312609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3590290 ↔ P 32312609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 359435. -/
theorem cell1_meet : iter 16 3590290 = iter 16 32312609 := by
  decide +kernel
/-- Cell 2 at j = 1558: u = 7 + 1558*8 = 12471, B = 7183378, arrivals 126/148. -/
theorem cell2_arrivals :
    iter 126 7183378 = 1 ∧ iter 148 64650401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7183378 ↔ P 64650401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 7183378 = iter 147 64650401 := by
  decide +kernel
/-- Cell 3 at j = 1558: u = 11 + 1558*16 = 24939, B = 14364946, arrivals 97/173. -/
theorem cell3_arrivals :
    iter 97 14364946 = 1 ∧ iter 173 129284513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14364946 ↔ P 129284513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 14364946 = iter 172 129284513 := by
  decide +kernel
/-- Cell 4 at j = 1558: u = 19 + 1558*32 = 49875, B = 28728082, arrivals 71/155. -/
theorem cell4_arrivals :
    iter 71 28728082 = 1 ∧ iter 155 258552737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28728082 ↔ P 258552737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 28728082 = iter 154 258552737 := by
  decide +kernel
/-- Cell 5 at j = 1558: u = 3 + 1558*64 = 99715, B = 57435922, arrivals 102/175. -/
theorem cell5_arrivals :
    iter 102 57435922 = 1 ∧ iter 175 516923297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57435922 ↔ P 516923297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57435922 ≠ iter k 516923297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1558: u = 99 + 1558*128 = 199523, B = 114925330, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 114925330 = 1 ∧ iter 103 1034327969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114925330 ↔ P 1034327969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 3887495. -/
theorem cell6_meet : iter 35 114925330 = iter 35 1034327969 := by
  decide +kernel
/-- Cell 7 at j = 1558: u = 35 + 1558*256 = 398883, B = 229756690, arrivals 177/93. -/
theorem cell7_arrivals :
    iter 177 229756690 = 1 ∧ iter 93 2067810209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229756690 ↔ P 2067810209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 176, value 2. -/
theorem cell7_meet : iter 176 229756690 = iter 176 2067810209 := by
  decide +kernel
/-- Cell 8 at j = 1558: u = 419 + 1558*512 = 798115, B = 459714322, arrivals 102/197. -/
theorem cell8_arrivals :
    iter 102 459714322 = 1 ∧ iter 197 4137428897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459714322 ↔ P 4137428897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 459714322 ≠ iter k 4137428897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1558: u = 675 + 1558*1024 = 1596067, B = 919334674, arrivals 179/179. -/
theorem cell9_arrivals :
    iter 179 919334674 = 1 ∧ iter 179 8274012065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919334674 ↔ P 8274012065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 16604144. -/
theorem cell9_meet : iter 47 919334674 = iter 47 8274012065 := by
  decide +kernel
/-- Cell 10 at j = 1558: u = 163 + 1558*2048 = 3190947, B = 1837985554, arrivals 96/107. -/
theorem cell10_arrivals :
    iter 96 1837985554 = 1 ∧ iter 107 16541869985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1837985554 ↔ P 16541869985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1837985554 ≠ iter k 16541869985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1558: u = 1187 + 1558*4096 = 6382755, B = 3676466962, arrivals 162/219. -/
theorem cell11_arrivals :
    iter 162 3676466962 = 1 ∧ iter 219 33088202657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3676466962 ↔ P 33088202657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3676466962 ≠ iter k 33088202657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1558: u = 7331 + 1558*8192 = 12770467, B = 7355789074, arrivals 106/182. -/
theorem cell12_arrivals :
    iter 106 7355789074 = 1 ∧ iter 182 66202101665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7355789074 ↔ P 66202101665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7355789074 = iter 181 66202101665 := by
  decide +kernel
/-- Cell 13 at j = 1558: u = 3235 + 1558*16384 = 25529507, B = 14704996114, arrivals 145/183. -/
theorem cell13_arrivals :
    iter 145 14704996114 = 1 ∧ iter 183 132344965025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14704996114 ↔ P 132344965025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 14704996114 = iter 182 132344965025 := by
  decide +kernel
/-- Cell 14 at j = 1558: u = 11427 + 1558*32768 = 51063971, B = 29412847378, arrivals 138/241. -/
theorem cell14_arrivals :
    iter 138 29412847378 = 1 ∧ iter 241 264715626401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29412847378 ↔ P 264715626401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29412847378 ≠ iter k 264715626401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1558: u = 27811 + 1558*131072 = 204237987, B = 117641080594, arrivals 186/232. -/
theorem cell16_arrivals :
    iter 186 117641080594 = 1 ∧ iter 232 1058769725345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117641080594 ↔ P 1058769725345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 231, value 2. -/
theorem cell16_meet : iter 231 117641080594 = iter 231 1058769725345 := by
  decide +kernel
/-- Cell 17 at j = 1558: u = 224419 + 1558*262144 = 408644771, B = 235379388178, arrivals 114/141. -/
theorem cell17_arrivals :
    iter 114 235379388178 = 1 ∧ iter 141 2118414493601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235379388178 ↔ P 2118414493601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 235379388178 ≠ iter k 2118414493601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1558: u = 93347 + 1558*524288 = 816934051, B = 470554013458, arrivals 169/164. -/
theorem cell18_arrivals :
    iter 169 470554013458 = 1 ∧ iter 164 4234986121121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470554013458 ↔ P 4234986121121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 470554013458 ≠ iter k 4234986121121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1558: u = 409824419 + 1558*452984832 = 706160192675, B = 406748270980882, arrivals 239/220. -/
theorem cell28_arrivals :
    iter 239 406748270980882 = 1 ∧ iter 220 3660734438827937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406748270980882 ↔ P 3660734438827937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 406748270980882 ≠ iter k 3660734438827937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1558: [0, 5, 8, 10, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1794898 ≠ iter k 16154081 ∧
    iter k 57435922 ≠ iter k 516923297 ∧
    iter k 459714322 ≠ iter k 4137428897 ∧
    iter k 1837985554 ≠ iter k 16541869985 ∧
    iter k 3676466962 ≠ iter k 33088202657 ∧
    iter k 29412847378 ≠ iter k 264715626401 ∧
    iter k 235379388178 ≠ iter k 2118414493601 ∧
    iter k 470554013458 ≠ iter k 4234986121121 ∧
    iter k 406748270980882 ≠ iter k 3660734438827937 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1558
