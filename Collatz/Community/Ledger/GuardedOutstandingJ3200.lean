set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3200.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3200, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3200 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3200.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3200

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










/-- Cell 0 at j = 3200: u = 0 + 3200*2 = 6400, B = 3686482, arrivals 87/109. -/
theorem cell0_arrivals :
    iter 87 3686482 = 1 ∧ iter 109 33178337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3686482 ↔ P 33178337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3686482 = iter 108 33178337 := by
  decide +kernel
/-- Cell 1 at j = 3200: u = 1 + 3200*4 = 12801, B = 7373458, arrivals 110/283. -/
theorem cell1_arrivals :
    iter 110 7373458 = 1 ∧ iter 283 66361121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7373458 ↔ P 66361121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7373458 ≠ iter k 66361121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3200: u = 7 + 3200*8 = 25607, B = 14749714, arrivals 89/97. -/
theorem cell2_arrivals :
    iter 89 14749714 = 1 ∧ iter 97 132747425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14749714 ↔ P 132747425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 14749714 = iter 96 132747425 := by
  decide +kernel
/-- Cell 3 at j = 3200: u = 11 + 3200*16 = 51211, B = 29497618, arrivals 112/144. -/
theorem cell3_arrivals :
    iter 112 29497618 = 1 ∧ iter 144 265478561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29497618 ↔ P 265478561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 29497618 = iter 143 265478561 := by
  decide +kernel
/-- Cell 4 at j = 3200: u = 19 + 3200*32 = 102419, B = 58993426, arrivals 145/113. -/
theorem cell4_arrivals :
    iter 145 58993426 = 1 ∧ iter 113 530940833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58993426 ↔ P 530940833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 58993426 = iter 144 530940833 := by
  decide +kernel
/-- Cell 5 at j = 3200: u = 3 + 3200*64 = 204803, B = 117966610, arrivals 146/114. -/
theorem cell5_arrivals :
    iter 146 117966610 = 1 ∧ iter 114 1061699489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117966610 ↔ P 1061699489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 117966610 = iter 145 1061699489 := by
  decide +kernel
/-- Cell 6 at j = 3200: u = 99 + 3200*128 = 409699, B = 235986706, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 235986706 = 1 ∧ iter 115 2123880353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235986706 ↔ P 2123880353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 6393251. -/
theorem cell6_meet : iter 48 235986706 = iter 48 2123880353 := by
  decide +kernel
/-- Cell 7 at j = 3200: u = 35 + 3200*256 = 819235, B = 471879442, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 471879442 = 1 ∧ iter 102 4246914977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471879442 ↔ P 4246914977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47241227. -/
theorem cell7_meet : iter 16 471879442 = iter 16 4246914977 := by
  decide +kernel
/-- Cell 8 at j = 3200: u = 419 + 3200*512 = 1638819, B = 943959826, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 943959826 = 1 ∧ iter 103 8495638433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943959826 ↔ P 8495638433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 70876928. -/
theorem cell8_meet : iter 18 943959826 = iter 18 8495638433 := by
  decide +kernel
/-- Cell 9 at j = 3200: u = 675 + 3200*1024 = 3277475, B = 1887825682, arrivals 118/180. -/
theorem cell9_arrivals :
    iter 118 1887825682 = 1 ∧ iter 180 16990431137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1887825682 ↔ P 16990431137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1887825682 = iter 179 16990431137 := by
  decide +kernel
/-- Cell 10 at j = 3200: u = 163 + 3200*2048 = 6553763, B = 3774967570, arrivals 97/219. -/
theorem cell10_arrivals :
    iter 97 3774967570 = 1 ∧ iter 219 33974708129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3774967570 ↔ P 33974708129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3774967570 = iter 218 33974708129 := by
  decide +kernel
/-- Cell 11 at j = 3200: u = 1187 + 3200*4096 = 13108387, B = 7550430994, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 7550430994 = 1 ∧ iter 98 67953878945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7550430994 ↔ P 67953878945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 94808. -/
theorem cell11_meet : iter 67 7550430994 = iter 67 67953878945 := by
  decide +kernel
/-- Cell 12 at j = 3200: u = 7331 + 3200*8192 = 26221731, B = 15103717138, arrivals 153/137. -/
theorem cell12_arrivals :
    iter 153 15103717138 = 1 ∧ iter 137 135933454241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15103717138 ↔ P 135933454241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 15103717138 = iter 152 135933454241 := by
  decide +kernel
/-- Cell 13 at j = 3200: u = 3235 + 3200*16384 = 52432035, B = 30200852242, arrivals 138/154. -/
theorem cell13_arrivals :
    iter 138 30200852242 = 1 ∧ iter 154 271807670177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30200852242 ↔ P 271807670177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 30200852242 = iter 153 271807670177 := by
  decide +kernel
/-- Cell 14 at j = 3200: u = 11427 + 3200*32768 = 104869027, B = 60404559634, arrivals 296/296. -/
theorem cell14_arrivals :
    iter 296 60404559634 = 1 ∧ iter 296 543641036705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60404559634 ↔ P 543641036705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 115063175. -/
theorem cell14_meet : iter 55 60404559634 = iter 55 543641036705 := by
  decide +kernel
/-- Cell 16 at j = 3200: u = 27811 + 3200*131072 = 419458211, B = 241607929618, arrivals 157/206. -/
theorem cell16_arrivals :
    iter 157 241607929618 = 1 ∧ iter 206 2174471366561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241607929618 ↔ P 2174471366561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 241607929618 ≠ iter k 2174471366561 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3200: u = 224419 + 3200*262144 = 839085219, B = 483313086226, arrivals 253/126. -/
theorem cell17_arrivals :
    iter 253 483313086226 = 1 ∧ iter 126 4349817776033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483313086226 ↔ P 4349817776033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 483313086226 ≠ iter k 4349817776033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3200: u = 93347 + 3200*524288 = 1677814947, B = 966421409554, arrivals 143/127. -/
theorem cell18_arrivals :
    iter 143 966421409554 = 1 ∧ iter 127 8697792685985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966421409554 ↔ P 8697792685985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 966421409554 = iter 142 8697792685985 := by
  decide +kernel
/-- Cell 28 at j = 3200: u = 409824419 + 3200*452984832 = 1449961286819, B = 835177701207826, arrivals 164/216. -/
theorem cell28_arrivals :
    iter 164 835177701207826 = 1 ∧ iter 216 7516599310870433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835177701207826 ↔ P 7516599310870433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 835177701207826 = iter 215 7516599310870433 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3200: [1, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7373458 ≠ iter k 66361121 ∧
    iter k 241607929618 ≠ iter k 2174471366561 ∧
    iter k 483313086226 ≠ iter k 4349817776033 :=
  ⟨cell1_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3200
