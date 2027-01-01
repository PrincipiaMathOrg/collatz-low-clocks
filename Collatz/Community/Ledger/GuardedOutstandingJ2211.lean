set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2211.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2211, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2211 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2211.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2211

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










/-- Cell 0 at j = 2211: u = 0 + 2211*2 = 4422, B = 2547154, arrivals 142/180. -/
theorem cell0_arrivals :
    iter 142 2547154 = 1 ∧ iter 180 22924385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2547154 ↔ P 22924385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 2547154 = iter 179 22924385 := by
  decide +kernel
/-- Cell 1 at j = 2211: u = 1 + 2211*4 = 8845, B = 5094802, arrivals 170/59. -/
theorem cell1_arrivals :
    iter 170 5094802 = 1 ∧ iter 59 45853217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5094802 ↔ P 45853217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5094802 ≠ iter k 45853217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2211: u = 7 + 2211*8 = 17695, B = 10192402, arrivals 117/136. -/
theorem cell2_arrivals :
    iter 117 10192402 = 1 ∧ iter 136 91731617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10192402 ↔ P 91731617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10192402 ≠ iter k 91731617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2211: u = 11 + 2211*16 = 35387, B = 20382994, arrivals 145/99. -/
theorem cell3_arrivals :
    iter 145 20382994 = 1 ∧ iter 99 183446945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20382994 ↔ P 183446945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 20382994 = iter 144 183446945 := by
  decide +kernel
/-- Cell 4 at j = 2211: u = 19 + 2211*32 = 70771, B = 40764178, arrivals 92/165. -/
theorem cell4_arrivals :
    iter 92 40764178 = 1 ∧ iter 165 366877601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40764178 ↔ P 366877601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40764178 ≠ iter k 366877601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2211: u = 3 + 2211*64 = 141507, B = 81508114, arrivals 166/101. -/
theorem cell5_arrivals :
    iter 166 81508114 = 1 ∧ iter 101 733573025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81508114 ↔ P 733573025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81508114 ≠ iter k 733573025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2211: u = 99 + 2211*128 = 283107, B = 163069714, arrivals 175/140. -/
theorem cell6_arrivals :
    iter 175 163069714 = 1 ∧ iter 140 1467627425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163069714 ↔ P 1467627425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 163069714 ≠ iter k 1467627425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2211: u = 35 + 2211*256 = 566051, B = 326045458, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 326045458 = 1 ∧ iter 149 2934409121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326045458 ↔ P 2934409121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 91, value 3503. -/
theorem cell7_meet : iter 91 326045458 = iter 91 2934409121 := by
  decide +kernel
/-- Cell 8 at j = 2211: u = 419 + 2211*512 = 1132451, B = 652291858, arrivals 142/96. -/
theorem cell8_arrivals :
    iter 142 652291858 = 1 ∧ iter 96 5870626721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652291858 ↔ P 5870626721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 652291858 = iter 141 5870626721 := by
  decide +kernel
/-- Cell 9 at j = 2211: u = 675 + 2211*1024 = 2264739, B = 1304489746, arrivals 170/208. -/
theorem cell9_arrivals :
    iter 170 1304489746 = 1 ∧ iter 208 11740407713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1304489746 ↔ P 11740407713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 207, value 2. -/
theorem cell9_meet : iter 207 1304489746 = iter 207 11740407713 := by
  decide +kernel
/-- Cell 10 at j = 2211: u = 163 + 2211*2048 = 4528291, B = 2608295698, arrivals 179/255. -/
theorem cell10_arrivals :
    iter 179 2608295698 = 1 ∧ iter 255 23474661281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2608295698 ↔ P 23474661281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 254, value 2. -/
theorem cell10_meet : iter 254 2608295698 = iter 254 23474661281 := by
  decide +kernel
/-- Cell 11 at j = 2211: u = 1187 + 2211*4096 = 9057443, B = 5217087250, arrivals 118/256. -/
theorem cell11_arrivals :
    iter 118 5217087250 = 1 ∧ iter 256 46953785249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5217087250 ↔ P 46953785249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 255, value 2. -/
theorem cell11_meet : iter 255 5217087250 = iter 255 46953785249 := by
  decide +kernel
/-- Cell 12 at j = 2211: u = 7331 + 2211*8192 = 18119843, B = 10437029650, arrivals 173/173. -/
theorem cell12_arrivals :
    iter 173 10437029650 = 1 ∧ iter 173 93933266849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10437029650 ↔ P 93933266849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 116, value 5327. -/
theorem cell12_meet : iter 116 10437029650 = iter 116 93933266849 := by
  decide +kernel
/-- Cell 13 at j = 2211: u = 3235 + 2211*16384 = 36228259, B = 20867477266, arrivals 155/212. -/
theorem cell13_arrivals :
    iter 155 20867477266 = 1 ∧ iter 212 187807295393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20867477266 ↔ P 187807295393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20867477266 ≠ iter k 187807295393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2211: u = 11427 + 2211*32768 = 72461475, B = 41737809682, arrivals 213/156. -/
theorem cell14_arrivals :
    iter 213 41737809682 = 1 ∧ iter 156 375640287137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41737809682 ↔ P 375640287137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41737809682 ≠ iter k 375640287137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2211: u = 27811 + 2211*131072 = 289828003, B = 166940929810, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 166940929810 = 1 ∧ iter 177 1502468368289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166940929810 ↔ P 1502468368289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 495757469. -/
theorem cell16_meet : iter 29 166940929810 = iter 29 1502468368289 := by
  decide +kernel
/-- Cell 17 at j = 2211: u = 224419 + 2211*262144 = 579824803, B = 333979086610, arrivals 178/186. -/
theorem cell17_arrivals :
    iter 178 333979086610 = 1 ∧ iter 186 3005811779489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333979086610 ↔ P 3005811779489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 333979086610 = iter 185 3005811779489 := by
  decide +kernel
/-- Cell 18 at j = 2211: u = 93347 + 2211*524288 = 1159294115, B = 667753410322, arrivals 125/244. -/
theorem cell18_arrivals :
    iter 125 667753410322 = 1 ∧ iter 244 6009780692897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667753410322 ↔ P 6009780692897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 667753410322 ≠ iter k 6009780692897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2211: u = 409824419 + 2211*452984832 = 1001959287971, B = 577128549871378, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 577128549871378 = 1 ∧ iter 241 5194156948842401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577128549871378 ↔ P 5194156948842401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 171580963844. -/
theorem cell28_meet : iter 45 577128549871378 = iter 45 5194156948842401 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2211: [1, 2, 4, 5, 6, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5094802 ≠ iter k 45853217 ∧
    iter k 10192402 ≠ iter k 91731617 ∧
    iter k 40764178 ≠ iter k 366877601 ∧
    iter k 81508114 ≠ iter k 733573025 ∧
    iter k 163069714 ≠ iter k 1467627425 ∧
    iter k 20867477266 ≠ iter k 187807295393 ∧
    iter k 41737809682 ≠ iter k 375640287137 ∧
    iter k 667753410322 ≠ iter k 6009780692897 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2211
