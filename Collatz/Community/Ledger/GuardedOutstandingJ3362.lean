set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3362.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3362, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3362 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3362.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3362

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










/-- Cell 0 at j = 3362: u = 0 + 3362*2 = 6724, B = 3873106, arrivals 84/206. -/
theorem cell0_arrivals :
    iter 84 3873106 = 1 ∧ iter 206 34857953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3873106 ↔ P 34857953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3873106 = iter 205 34857953 := by
  decide +kernel
/-- Cell 1 at j = 3362: u = 1 + 3362*4 = 13449, B = 7746706, arrivals 207/88. -/
theorem cell1_arrivals :
    iter 207 7746706 = 1 ∧ iter 88 69720353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7746706 ↔ P 69720353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7746706 ≠ iter k 69720353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3362: u = 7 + 3362*8 = 26903, B = 15496210, arrivals 116/89. -/
theorem cell2_arrivals :
    iter 116 15496210 = 1 ∧ iter 89 139465889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15496210 ↔ P 139465889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15496210 ≠ iter k 139465889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3362: u = 11 + 3362*16 = 53803, B = 30990610, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 30990610 = 1 ∧ iter 87 278915489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30990610 ↔ P 278915489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 7853357. -/
theorem cell3_meet : iter 21 30990610 = iter 21 278915489 := by
  decide +kernel
/-- Cell 4 at j = 3362: u = 19 + 3362*32 = 107603, B = 61979410, arrivals 183/210. -/
theorem cell4_arrivals :
    iter 183 61979410 = 1 ∧ iter 210 557814689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61979410 ↔ P 557814689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61979410 ≠ iter k 557814689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3362: u = 3 + 3362*64 = 215171, B = 123938578, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 123938578 = 1 ∧ iter 127 1115447201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123938578 ↔ P 1115447201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 10469126. -/
theorem cell5_meet : iter 21 123938578 = iter 21 1115447201 := by
  decide +kernel
/-- Cell 6 at j = 3362: u = 99 + 3362*128 = 430435, B = 247930642, arrivals 147/155. -/
theorem cell6_arrivals :
    iter 147 247930642 = 1 ∧ iter 155 2231375777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247930642 ↔ P 2231375777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 247930642 = iter 154 2231375777 := by
  decide +kernel
/-- Cell 7 at j = 3362: u = 35 + 3362*256 = 860707, B = 495767314, arrivals 194/167. -/
theorem cell7_arrivals :
    iter 194 495767314 = 1 ∧ iter 167 4461905825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495767314 ↔ P 4461905825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 495767314 ≠ iter k 4461905825 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3362: u = 419 + 3362*512 = 1721763, B = 991735570, arrivals 157/149. -/
theorem cell8_arrivals :
    iter 157 991735570 = 1 ∧ iter 149 8925620129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991735570 ↔ P 8925620129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 991735570 = iter 156 8925620129 := by
  decide +kernel
/-- Cell 9 at j = 3362: u = 675 + 3362*1024 = 3443363, B = 1983377170, arrivals 93/158. -/
theorem cell9_arrivals :
    iter 93 1983377170 = 1 ∧ iter 158 17850394529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1983377170 ↔ P 17850394529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1983377170 ≠ iter k 17850394529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3362: u = 163 + 3362*2048 = 6885539, B = 3966070546, arrivals 151/159. -/
theorem cell10_arrivals :
    iter 151 3966070546 = 1 ∧ iter 159 35694634913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3966070546 ↔ P 35694634913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 3966070546 = iter 158 35694634913 := by
  decide +kernel
/-- Cell 11 at j = 3362: u = 1187 + 3362*4096 = 13771939, B = 7932636946, arrivals 236/133. -/
theorem cell11_arrivals :
    iter 236 7932636946 = 1 ∧ iter 133 71393732513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7932636946 ↔ P 71393732513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7932636946 ≠ iter k 71393732513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3362: u = 7331 + 3362*8192 = 27548835, B = 15868129042, arrivals 99/99. -/
theorem cell12_arrivals :
    iter 99 15868129042 = 1 ∧ iter 99 142813161377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15868129042 ↔ P 142813161377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 209909. -/
theorem cell12_meet : iter 59 15868129042 = iter 59 142813161377 := by
  decide +kernel
/-- Cell 13 at j = 3362: u = 3235 + 3362*16384 = 55086243, B = 31729676050, arrivals 173/173. -/
theorem cell13_arrivals :
    iter 173 31729676050 = 1 ∧ iter 173 285567084449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31729676050 ↔ P 285567084449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 22360340. -/
theorem cell13_meet : iter 39 31729676050 = iter 39 285567084449 := by
  decide +kernel
/-- Cell 14 at j = 3362: u = 11427 + 3362*32768 = 110177443, B = 63462207250, arrivals 201/155. -/
theorem cell14_arrivals :
    iter 201 63462207250 = 1 ∧ iter 155 571159865249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63462207250 ↔ P 571159865249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 63462207250 = iter 200 571159865249 := by
  decide +kernel
/-- Cell 16 at j = 3362: u = 27811 + 3362*131072 = 440691875, B = 253838520082, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 253838520082 = 1 ∧ iter 138 2284546680737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253838520082 ↔ P 2284546680737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 848040293. -/
theorem cell16_meet : iter 32 253838520082 = iter 32 2284546680737 := by
  decide +kernel
/-- Cell 17 at j = 3362: u = 224419 + 3362*262144 = 881552547, B = 507774267154, arrivals 166/318. -/
theorem cell17_arrivals :
    iter 166 507774267154 = 1 ∧ iter 318 4569968404385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507774267154 ↔ P 4569968404385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 317, value 2. -/
theorem cell17_meet : iter 317 507774267154 = iter 317 4569968404385 := by
  decide +kernel
/-- Cell 18 at j = 3362: u = 93347 + 3362*524288 = 1762749603, B = 1015343771410, arrivals 140/197. -/
theorem cell18_arrivals :
    iter 140 1015343771410 = 1 ∧ iter 197 9138093942689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015343771410 ↔ P 9138093942689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1015343771410 ≠ iter k 9138093942689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3362: u = 409824419 + 3362*452984832 = 1523344829603, B = 877446621851410, arrivals 175/202. -/
theorem cell28_arrivals :
    iter 175 877446621851410 = 1 ∧ iter 202 7897019596662689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877446621851410 ↔ P 7897019596662689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 877446621851410 ≠ iter k 7897019596662689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3362: [1, 2, 4, 7, 9, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7746706 ≠ iter k 69720353 ∧
    iter k 15496210 ≠ iter k 139465889 ∧
    iter k 61979410 ≠ iter k 557814689 ∧
    iter k 495767314 ≠ iter k 4461905825 ∧
    iter k 1983377170 ≠ iter k 17850394529 ∧
    iter k 7932636946 ≠ iter k 71393732513 ∧
    iter k 1015343771410 ≠ iter k 9138093942689 ∧
    iter k 877446621851410 ≠ iter k 7897019596662689 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3362
