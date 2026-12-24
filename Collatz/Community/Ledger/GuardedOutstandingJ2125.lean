set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2125.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2125, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2125 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2125.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2125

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










/-- Cell 0 at j = 2125: u = 0 + 2125*2 = 4250, B = 2448082, arrivals 80/96. -/
theorem cell0_arrivals :
    iter 80 2448082 = 1 ∧ iter 96 22032737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2448082 ↔ P 22032737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2448082 = iter 95 22032737 := by
  decide +kernel
/-- Cell 1 at j = 2125: u = 1 + 2125*4 = 8501, B = 4896658, arrivals 135/78. -/
theorem cell1_arrivals :
    iter 135 4896658 = 1 ∧ iter 78 44069921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4896658 ↔ P 44069921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4896658 ≠ iter k 44069921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2125: u = 7 + 2125*8 = 17007, B = 9796114, arrivals 82/79. -/
theorem cell2_arrivals :
    iter 82 9796114 = 1 ∧ iter 79 88165025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9796114 ↔ P 88165025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9796114 ≠ iter k 88165025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2125: u = 11 + 2125*16 = 34011, B = 19590418, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 19590418 = 1 ∧ iter 118 176313761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19590418 ↔ P 176313761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 605252. -/
theorem cell3_meet : iter 70 19590418 = iter 70 176313761 := by
  decide +kernel
/-- Cell 4 at j = 2125: u = 19 + 2125*32 = 68019, B = 39179026, arrivals 84/138. -/
theorem cell4_arrivals :
    iter 84 39179026 = 1 ∧ iter 138 352611233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39179026 ↔ P 352611233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 39179026 = iter 137 352611233 := by
  decide +kernel
/-- Cell 5 at j = 2125: u = 3 + 2125*64 = 136003, B = 78337810, arrivals 120/101. -/
theorem cell5_arrivals :
    iter 120 78337810 = 1 ∧ iter 101 705040289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78337810 ↔ P 705040289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78337810 ≠ iter k 705040289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2125: u = 99 + 2125*128 = 272099, B = 156729106, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 156729106 = 1 ∧ iter 186 1410561953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156729106 ↔ P 1410561953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 209. -/
theorem cell6_meet : iter 159 156729106 = iter 159 1410561953 := by
  decide +kernel
/-- Cell 7 at j = 2125: u = 35 + 2125*256 = 544035, B = 313364242, arrivals 122/84. -/
theorem cell7_arrivals :
    iter 122 313364242 = 1 ∧ iter 84 2820278177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313364242 ↔ P 2820278177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 121, value 2. -/
theorem cell7_meet : iter 121 313364242 = iter 121 2820278177 := by
  decide +kernel
/-- Cell 8 at j = 2125: u = 419 + 2125*512 = 1088419, B = 626929426, arrivals 88/142. -/
theorem cell8_arrivals :
    iter 88 626929426 = 1 ∧ iter 142 5642364833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626929426 ↔ P 5642364833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 626929426 = iter 141 5642364833 := by
  decide +kernel
/-- Cell 9 at j = 2125: u = 675 + 2125*1024 = 2176675, B = 1253764882, arrivals 143/124. -/
theorem cell9_arrivals :
    iter 143 1253764882 = 1 ∧ iter 124 11283883937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253764882 ↔ P 11283883937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1253764882 ≠ iter k 11283883937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2125: u = 163 + 2125*2048 = 4352163, B = 2506845970, arrivals 106/106. -/
theorem cell10_arrivals :
    iter 106 2506845970 = 1 ∧ iter 106 22561613729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2506845970 ↔ P 22561613729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 176861. -/
theorem cell10_meet : iter 55 2506845970 = iter 55 22561613729 := by
  decide +kernel
/-- Cell 11 at j = 2125: u = 1187 + 2125*4096 = 8705187, B = 5014187794, arrivals 126/202. -/
theorem cell11_arrivals :
    iter 126 5014187794 = 1 ∧ iter 202 45127690145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5014187794 ↔ P 45127690145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 5014187794 = iter 201 45127690145 := by
  decide +kernel
/-- Cell 12 at j = 2125: u = 7331 + 2125*8192 = 17415331, B = 10031230738, arrivals 89/127. -/
theorem cell12_arrivals :
    iter 89 10031230738 = 1 ∧ iter 127 90281076641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10031230738 ↔ P 90281076641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 2. -/
theorem cell12_meet : iter 126 10031230738 = iter 126 90281076641 := by
  decide +kernel
/-- Cell 13 at j = 2125: u = 3235 + 2125*16384 = 34819235, B = 20055879442, arrivals 82/185. -/
theorem cell13_arrivals :
    iter 82 20055879442 = 1 ∧ iter 185 180502914977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20055879442 ↔ P 180502914977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20055879442 ≠ iter k 180502914977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2125: u = 11427 + 2125*32768 = 69643427, B = 40114614034, arrivals 129/205. -/
theorem cell14_arrivals :
    iter 129 40114614034 = 1 ∧ iter 205 361031526305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40114614034 ↔ P 361031526305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 40114614034 = iter 204 361031526305 := by
  decide +kernel
/-- Cell 16 at j = 2125: u = 27811 + 2125*131072 = 278555811, B = 160448147218, arrivals 131/188. -/
theorem cell16_arrivals :
    iter 131 160448147218 = 1 ∧ iter 188 1444033324961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160448147218 ↔ P 1444033324961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 160448147218 ≠ iter k 1444033324961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2125: u = 224419 + 2125*262144 = 557280419, B = 320993521426, arrivals 151/208. -/
theorem cell17_arrivals :
    iter 151 320993521426 = 1 ∧ iter 208 2888941692833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320993521426 ↔ P 2888941692833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 320993521426 ≠ iter k 2888941692833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2125: u = 93347 + 2125*524288 = 1114205347, B = 641782279954, arrivals 95/182. -/
theorem cell18_arrivals :
    iter 95 641782279954 = 1 ∧ iter 182 5776040519585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641782279954 ↔ P 5776040519585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 641782279954 ≠ iter k 5776040519585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2125: u = 409824419 + 2125*452984832 = 963002592419, B = 554689493233426, arrivals 203/233. -/
theorem cell28_arrivals :
    iter 203 554689493233426 = 1 ∧ iter 233 4992205439100833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554689493233426 ↔ P 4992205439100833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 554689493233426 = iter 232 4992205439100833 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2125: [1, 2, 5, 9, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4896658 ≠ iter k 44069921 ∧
    iter k 9796114 ≠ iter k 88165025 ∧
    iter k 78337810 ≠ iter k 705040289 ∧
    iter k 1253764882 ≠ iter k 11283883937 ∧
    iter k 20055879442 ≠ iter k 180502914977 ∧
    iter k 160448147218 ≠ iter k 1444033324961 ∧
    iter k 320993521426 ≠ iter k 2888941692833 ∧
    iter k 641782279954 ≠ iter k 5776040519585 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2125
