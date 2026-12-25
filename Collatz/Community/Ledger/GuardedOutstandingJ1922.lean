set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1922.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1922, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1922 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1922.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1922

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










/-- Cell 0 at j = 1922: u = 0 + 1922*2 = 3844, B = 2214226, arrivals 110/94. -/
theorem cell0_arrivals :
    iter 110 2214226 = 1 ∧ iter 94 19928033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2214226 ↔ P 19928033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2214226 = iter 109 19928033 := by
  decide +kernel
/-- Cell 1 at j = 1922: u = 1 + 1922*4 = 7689, B = 4428946, arrivals 95/81. -/
theorem cell1_arrivals :
    iter 95 4428946 = 1 ∧ iter 81 39860513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4428946 ↔ P 39860513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 4428946 = iter 94 39860513 := by
  decide +kernel
/-- Cell 2 at j = 1922: u = 7 + 1922*8 = 15383, B = 8860690, arrivals 96/101. -/
theorem cell2_arrivals :
    iter 96 8860690 = 1 ∧ iter 101 79746209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8860690 ↔ P 79746209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8860690 ≠ iter k 79746209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1922: u = 11 + 1922*16 = 30763, B = 17719570, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 17719570 = 1 ∧ iter 129 159476129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17719570 ↔ P 159476129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1683875. -/
theorem cell3_meet : iter 24 17719570 = iter 24 159476129 := by
  decide +kernel
/-- Cell 4 at j = 1922: u = 19 + 1922*32 = 61523, B = 35437330, arrivals 122/130. -/
theorem cell4_arrivals :
    iter 122 35437330 = 1 ∧ iter 130 318935969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35437330 ↔ P 318935969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 35437330 = iter 129 318935969 := by
  decide +kernel
/-- Cell 5 at j = 1922: u = 3 + 1922*64 = 123011, B = 70854418, arrivals 131/99. -/
theorem cell5_arrivals :
    iter 131 70854418 = 1 ∧ iter 99 637689761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70854418 ↔ P 637689761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 70854418 = iter 130 637689761 := by
  decide +kernel
/-- Cell 6 at j = 1922: u = 99 + 1922*128 = 246115, B = 141762322, arrivals 189/189. -/
theorem cell6_arrivals :
    iter 189 141762322 = 1 ∧ iter 189 1275860897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141762322 ↔ P 1275860897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 77, value 923825. -/
theorem cell6_meet : iter 77 141762322 = iter 77 1275860897 := by
  decide +kernel
/-- Cell 7 at j = 1922: u = 35 + 1922*256 = 492067, B = 283430674, arrivals 117/79. -/
theorem cell7_arrivals :
    iter 117 283430674 = 1 ∧ iter 79 2550876065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283430674 ↔ P 2550876065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 283430674 = iter 116 2550876065 := by
  decide +kernel
/-- Cell 8 at j = 1922: u = 419 + 1922*512 = 984483, B = 567062290, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 567062290 = 1 ∧ iter 134 5103560609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567062290 ↔ P 5103560609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 12787733. -/
theorem cell8_meet : iter 34 567062290 = iter 34 5103560609 := by
  decide +kernel
/-- Cell 9 at j = 1922: u = 675 + 1922*1024 = 1968803, B = 1134030610, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 1134030610 = 1 ∧ iter 103 10206275489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134030610 ↔ P 10206275489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 602. -/
theorem cell9_meet : iter 89 1134030610 = iter 89 10206275489 := by
  decide +kernel
/-- Cell 10 at j = 1922: u = 163 + 1922*2048 = 3936419, B = 2267377426, arrivals 82/104. -/
theorem cell10_arrivals :
    iter 82 2267377426 = 1 ∧ iter 104 20406396833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2267377426 ↔ P 20406396833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 103, value 2. -/
theorem cell10_meet : iter 103 2267377426 = iter 103 20406396833 := by
  decide +kernel
/-- Cell 11 at j = 1922: u = 1187 + 1922*4096 = 7873699, B = 4535250706, arrivals 83/105. -/
theorem cell11_arrivals :
    iter 83 4535250706 = 1 ∧ iter 105 40817256353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4535250706 ↔ P 40817256353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 2. -/
theorem cell11_meet : iter 104 4535250706 = iter 104 40817256353 := by
  decide +kernel
/-- Cell 12 at j = 1922: u = 7331 + 1922*8192 = 15752355, B = 9073356562, arrivals 149/122. -/
theorem cell12_arrivals :
    iter 149 9073356562 = 1 ∧ iter 122 81660209057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9073356562 ↔ P 81660209057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9073356562 ≠ iter k 81660209057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1922: u = 3235 + 1922*16384 = 31493283, B = 18140131090, arrivals 107/139. -/
theorem cell13_arrivals :
    iter 107 18140131090 = 1 ∧ iter 139 163261179809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18140131090 ↔ P 163261179809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 138, value 2. -/
theorem cell13_meet : iter 138 18140131090 = iter 138 163261179809 := by
  decide +kernel
/-- Cell 14 at j = 1922: u = 11427 + 1922*32768 = 62991523, B = 36283117330, arrivals 86/189. -/
theorem cell14_arrivals :
    iter 86 36283117330 = 1 ∧ iter 189 326548055969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36283117330 ↔ P 326548055969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36283117330 ≠ iter k 326548055969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1922: u = 27811 + 1922*131072 = 251948195, B = 145122160402, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 145122160402 = 1 ∧ iter 172 1306099443617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145122160402 ↔ P 1306099443617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 215481593. -/
theorem cell16_meet : iter 30 145122160402 = iter 30 1306099443617 := by
  decide +kernel
/-- Cell 17 at j = 1922: u = 224419 + 1922*262144 = 504065187, B = 290341547794, arrivals 154/219. -/
theorem cell17_arrivals :
    iter 154 290341547794 = 1 ∧ iter 219 2613073930145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290341547794 ↔ P 2613073930145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 290341547794 ≠ iter k 2613073930145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1922: u = 93347 + 1922*524288 = 1007774883, B = 580478332690, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 580478332690 = 1 ∧ iter 144 5224304994209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580478332690 ↔ P 5224304994209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 552869516. -/
theorem cell18_meet : iter 56 580478332690 = iter 56 5224304994209 := by
  decide +kernel
/-- Cell 28 at j = 1922: u = 409824419 + 1922*452984832 = 871046671523, B = 501722882797330, arrivals 117/160. -/
theorem cell28_arrivals :
    iter 117 501722882797330 = 1 ∧ iter 160 4515505945175969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501722882797330 ↔ P 4515505945175969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 501722882797330 ≠ iter k 4515505945175969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1922: [2, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8860690 ≠ iter k 79746209 ∧
    iter k 9073356562 ≠ iter k 81660209057 ∧
    iter k 36283117330 ≠ iter k 326548055969 ∧
    iter k 290341547794 ≠ iter k 2613073930145 ∧
    iter k 501722882797330 ≠ iter k 4515505945175969 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1922
