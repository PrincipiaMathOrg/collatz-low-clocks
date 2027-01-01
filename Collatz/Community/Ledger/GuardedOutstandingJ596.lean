set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 596.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 596, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 596 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 596.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ596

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










/-- Cell 0 at j = 596: u = 0 + 596*2 = 1192, B = 686674, arrivals 129/167. -/
theorem cell0_arrivals :
    iter 129 686674 = 1 ∧ iter 167 6180065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686674 ↔ P 6180065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 166, value 2. -/
theorem cell0_meet : iter 166 686674 = iter 166 6180065 := by
  decide +kernel
/-- Cell 1 at j = 596: u = 1 + 596*4 = 2385, B = 1373842, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 1373842 = 1 ∧ iter 73 12364577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1373842 ↔ P 12364577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 173. -/
theorem cell1_meet : iter 51 1373842 = iter 51 12364577 := by
  decide +kernel
/-- Cell 2 at j = 596: u = 7 + 596*8 = 4775, B = 2750482, arrivals 139/131. -/
theorem cell2_arrivals :
    iter 139 2750482 = 1 ∧ iter 131 24754337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2750482 ↔ P 24754337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 2750482 = iter 138 24754337 := by
  decide +kernel
/-- Cell 3 at j = 596: u = 11 + 596*16 = 9547, B = 5499154, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 5499154 = 1 ∧ iter 113 49492385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5499154 ↔ P 49492385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 1181. -/
theorem cell3_meet : iter 74 5499154 = iter 74 49492385 := by
  decide +kernel
/-- Cell 4 at j = 596: u = 19 + 596*32 = 19091, B = 10996498, arrivals 68/236. -/
theorem cell4_arrivals :
    iter 68 10996498 = 1 ∧ iter 236 98968481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10996498 ↔ P 98968481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 235, value 2. -/
theorem cell4_meet : iter 235 10996498 = iter 235 98968481 := by
  decide +kernel
/-- Cell 5 at j = 596: u = 3 + 596*64 = 38147, B = 21972754, arrivals 218/80. -/
theorem cell5_arrivals :
    iter 218 21972754 = 1 ∧ iter 80 197754785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21972754 ↔ P 197754785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 217, value 2. -/
theorem cell5_meet : iter 217 21972754 = iter 217 197754785 := by
  decide +kernel
/-- Cell 6 at j = 596: u = 99 + 596*128 = 76387, B = 43998994, arrivals 127/116. -/
theorem cell6_arrivals :
    iter 127 43998994 = 1 ∧ iter 116 395990945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43998994 ↔ P 395990945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43998994 ≠ iter k 395990945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 596: u = 35 + 596*256 = 152611, B = 87904018, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 87904018 = 1 ∧ iter 109 791136161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87904018 ↔ P 791136161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8800328. -/
theorem cell7_meet : iter 16 87904018 = iter 16 791136161 := by
  decide +kernel
/-- Cell 8 at j = 596: u = 419 + 596*512 = 305571, B = 176008978, arrivals 175/118. -/
theorem cell8_arrivals :
    iter 175 176008978 = 1 ∧ iter 118 1584080801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176008978 ↔ P 1584080801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 176008978 ≠ iter k 1584080801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 596: u = 675 + 596*1024 = 610979, B = 351923986, arrivals 176/176. -/
theorem cell9_arrivals :
    iter 176 351923986 = 1 ∧ iter 176 3167315873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351923986 ↔ P 3167315873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 31744730. -/
theorem cell9_meet : iter 32 351923986 = iter 32 3167315873 := by
  decide +kernel
/-- Cell 10 at j = 596: u = 163 + 596*2048 = 1220771, B = 703164178, arrivals 150/166. -/
theorem cell10_arrivals :
    iter 150 703164178 = 1 ∧ iter 166 6328477601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703164178 ↔ P 6328477601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 703164178 = iter 165 6328477601 := by
  decide +kernel
/-- Cell 11 at j = 596: u = 1187 + 596*4096 = 2442403, B = 1406824210, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 1406824210 = 1 ∧ iter 121 12661417889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1406824210 ↔ P 12661417889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 7050017. -/
theorem cell11_meet : iter 33 1406824210 = iter 33 12661417889 := by
  decide +kernel
/-- Cell 12 at j = 596: u = 7331 + 596*8192 = 4889763, B = 2816503570, arrivals 122/152. -/
theorem cell12_arrivals :
    iter 122 2816503570 = 1 ∧ iter 152 25348532129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2816503570 ↔ P 25348532129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 151, value 2. -/
theorem cell12_meet : iter 151 2816503570 = iter 151 25348532129 := by
  decide +kernel
/-- Cell 13 at j = 596: u = 3235 + 596*16384 = 9768099, B = 5626425106, arrivals 207/218. -/
theorem cell13_arrivals :
    iter 207 5626425106 = 1 ∧ iter 218 50637825953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5626425106 ↔ P 50637825953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5626425106 ≠ iter k 50637825953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 596: u = 11427 + 596*32768 = 19541155, B = 11255705362, arrivals 108/124. -/
theorem cell14_arrivals :
    iter 108 11255705362 = 1 ∧ iter 124 101301348257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11255705362 ↔ P 101301348257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 2. -/
theorem cell14_meet : iter 123 11255705362 = iter 123 101301348257 := by
  decide +kernel
/-- Cell 16 at j = 596: u = 27811 + 596*131072 = 78146723, B = 45012512530, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 45012512530 = 1 ∧ iter 183 405112612769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45012512530 ↔ P 405112612769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 1430669. -/
theorem cell16_meet : iter 72 45012512530 = iter 72 405112612769 := by
  decide +kernel
/-- Cell 17 at j = 596: u = 224419 + 596*262144 = 156462243, B = 90122252050, arrivals 127/176. -/
theorem cell17_arrivals :
    iter 127 90122252050 = 1 ∧ iter 176 811100268449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90122252050 ↔ P 811100268449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 90122252050 ≠ iter k 811100268449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 596: u = 93347 + 596*524288 = 312568995, B = 180039741202, arrivals 185/112. -/
theorem cell18_arrivals :
    iter 185 180039741202 = 1 ∧ iter 112 1620357670817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180039741202 ↔ P 1620357670817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 180039741202 ≠ iter k 1620357670817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 596: u = 409824419 + 596*452984832 = 270388784291, B = 155743939751698, arrivals 366/217. -/
theorem cell28_arrivals :
    iter 366 155743939751698 = 1 ∧ iter 217 1401695457765281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155743939751698 ↔ P 1401695457765281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 155743939751698 ≠ iter k 1401695457765281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 596: [6, 8, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 43998994 ≠ iter k 395990945 ∧
    iter k 176008978 ≠ iter k 1584080801 ∧
    iter k 5626425106 ≠ iter k 50637825953 ∧
    iter k 90122252050 ≠ iter k 811100268449 ∧
    iter k 180039741202 ≠ iter k 1620357670817 ∧
    iter k 155743939751698 ≠ iter k 1401695457765281 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ596
