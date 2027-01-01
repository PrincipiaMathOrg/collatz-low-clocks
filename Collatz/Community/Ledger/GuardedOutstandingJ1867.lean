set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1867.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1867, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1867 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1867.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1867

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










/-- Cell 0 at j = 1867: u = 0 + 1867*2 = 3734, B = 2150866, arrivals 129/102. -/
theorem cell0_arrivals :
    iter 129 2150866 = 1 ∧ iter 102 19357793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2150866 ↔ P 19357793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2150866 ≠ iter k 19357793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1867: u = 1 + 1867*4 = 7469, B = 4302226, arrivals 57/195. -/
theorem cell1_arrivals :
    iter 57 4302226 = 1 ∧ iter 195 38720033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4302226 ↔ P 38720033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 194, value 2. -/
theorem cell1_meet : iter 194 4302226 = iter 194 38720033 := by
  decide +kernel
/-- Cell 2 at j = 1867: u = 7 + 1867*8 = 14943, B = 8607250, arrivals 112/58. -/
theorem cell2_arrivals :
    iter 112 8607250 = 1 ∧ iter 58 77465249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8607250 ↔ P 77465249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 8607250 = iter 111 77465249 := by
  decide +kernel
/-- Cell 3 at j = 1867: u = 11 + 1867*16 = 29883, B = 17212690, arrivals 132/121. -/
theorem cell3_arrivals :
    iter 132 17212690 = 1 ∧ iter 121 154914209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17212690 ↔ P 154914209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17212690 ≠ iter k 154914209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1867: u = 19 + 1867*32 = 59763, B = 34423570, arrivals 160/244. -/
theorem cell4_arrivals :
    iter 160 34423570 = 1 ∧ iter 244 309812129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34423570 ↔ P 309812129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 243, value 2. -/
theorem cell4_meet : iter 243 34423570 = iter 243 309812129 := by
  decide +kernel
/-- Cell 5 at j = 1867: u = 3 + 1867*64 = 119491, B = 68826898, arrivals 88/96. -/
theorem cell5_arrivals :
    iter 88 68826898 = 1 ∧ iter 96 619442081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68826898 ↔ P 619442081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 2. -/
theorem cell5_meet : iter 95 68826898 = iter 95 619442081 := by
  decide +kernel
/-- Cell 6 at j = 1867: u = 99 + 1867*128 = 239075, B = 137707282, arrivals 181/135. -/
theorem cell6_arrivals :
    iter 181 137707282 = 1 ∧ iter 135 1239365537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137707282 ↔ P 1239365537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 137707282 = iter 180 1239365537 := by
  decide +kernel
/-- Cell 7 at j = 1867: u = 35 + 1867*256 = 477987, B = 275320594, arrivals 201/125. -/
theorem cell7_arrivals :
    iter 201 275320594 = 1 ∧ iter 125 2477885345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275320594 ↔ P 2477885345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 275320594 = iter 200 2477885345 := by
  decide +kernel
/-- Cell 8 at j = 1867: u = 419 + 1867*512 = 956323, B = 550842130, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 550842130 = 1 ∧ iter 137 4957579169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550842130 ↔ P 4957579169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 6987350. -/
theorem cell8_meet : iter 38 550842130 = iter 38 4957579169 := by
  decide +kernel
/-- Cell 9 at j = 1867: u = 675 + 1867*1024 = 1912483, B = 1101590290, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 1101590290 = 1 ∧ iter 165 9914312609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101590290 ↔ P 9914312609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 22081592. -/
theorem cell9_meet : iter 31 1101590290 = iter 31 9914312609 := by
  decide +kernel
/-- Cell 10 at j = 1867: u = 163 + 1867*2048 = 3823779, B = 2202496786, arrivals 204/250. -/
theorem cell10_arrivals :
    iter 204 2202496786 = 1 ∧ iter 250 19822471073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2202496786 ↔ P 19822471073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 249, value 2. -/
theorem cell10_meet : iter 249 2202496786 = iter 249 19822471073 := by
  decide +kernel
/-- Cell 11 at j = 1867: u = 1187 + 1867*4096 = 7648419, B = 4405489426, arrivals 232/113. -/
theorem cell11_arrivals :
    iter 232 4405489426 = 1 ∧ iter 113 39649404833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4405489426 ↔ P 39649404833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4405489426 ≠ iter k 39649404833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1867: u = 7331 + 1867*8192 = 15301795, B = 8813834002, arrivals 233/179. -/
theorem cell12_arrivals :
    iter 233 8813834002 = 1 ∧ iter 179 79324506017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8813834002 ↔ P 79324506017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 8813834002 = iter 232 79324506017 := by
  decide +kernel
/-- Cell 13 at j = 1867: u = 3235 + 1867*16384 = 30592163, B = 17621085970, arrivals 142/115. -/
theorem cell13_arrivals :
    iter 142 17621085970 = 1 ∧ iter 115 158589773729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17621085970 ↔ P 158589773729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17621085970 ≠ iter k 158589773729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1867: u = 11427 + 1867*32768 = 61189283, B = 35245027090, arrivals 105/132. -/
theorem cell14_arrivals :
    iter 105 35245027090 = 1 ∧ iter 132 317205243809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35245027090 ↔ P 317205243809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35245027090 ≠ iter k 317205243809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1867: u = 27811 + 1867*131072 = 244739235, B = 140969799442, arrivals 172/107. -/
theorem cell16_arrivals :
    iter 172 140969799442 = 1 ∧ iter 107 1268728194977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140969799442 ↔ P 1268728194977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 140969799442 ≠ iter k 1268728194977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1867: u = 224419 + 1867*262144 = 489647267, B = 282036825874, arrivals 135/135. -/
theorem cell17_arrivals :
    iter 135 282036825874 = 1 ∧ iter 135 2538331432865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282036825874 ↔ P 2538331432865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 840395. -/
theorem cell17_meet : iter 77 282036825874 = iter 77 2538331432865 := by
  decide +kernel
/-- Cell 18 at j = 1867: u = 93347 + 1867*524288 = 978939043, B = 563868888850, arrivals 120/155. -/
theorem cell18_arrivals :
    iter 120 563868888850 = 1 ∧ iter 155 5074819999649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563868888850 ↔ P 5074819999649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 563868888850 ≠ iter k 5074819999649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1867: u = 409824419 + 1867*452984832 = 846132505763, B = 487372323319570, arrivals 301/301. -/
theorem cell28_arrivals :
    iter 301 487372323319570 = 1 ∧ iter 301 4386350909876129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487372323319570 ↔ P 4386350909876129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 79, value 9802602551. -/
theorem cell28_meet : iter 79 487372323319570 = iter 79 4386350909876129 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1867: [0, 3, 11, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2150866 ≠ iter k 19357793 ∧
    iter k 17212690 ≠ iter k 154914209 ∧
    iter k 4405489426 ≠ iter k 39649404833 ∧
    iter k 17621085970 ≠ iter k 158589773729 ∧
    iter k 35245027090 ≠ iter k 317205243809 ∧
    iter k 140969799442 ≠ iter k 1268728194977 ∧
    iter k 563868888850 ≠ iter k 5074819999649 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1867
