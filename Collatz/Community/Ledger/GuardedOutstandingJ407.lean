set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 407.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 407, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 407 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 407.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ407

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










/-- Cell 0 at j = 407: u = 0 + 407*2 = 814, B = 468946, arrivals 176/73. -/
theorem cell0_arrivals :
    iter 176 468946 = 1 ∧ iter 73 4220513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468946 ↔ P 4220513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 468946 ≠ iter k 4220513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 407: u = 1 + 407*4 = 1629, B = 938386, arrivals 74/120. -/
theorem cell1_arrivals :
    iter 74 938386 = 1 ∧ iter 120 8445473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938386 ↔ P 8445473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 938386 = iter 119 8445473 := by
  decide +kernel
/-- Cell 2 at j = 407: u = 7 + 407*8 = 3263, B = 1879570, arrivals 75/75. -/
theorem cell2_arrivals :
    iter 75 1879570 = 1 ∧ iter 75 16916129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1879570 ↔ P 16916129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 1415. -/
theorem cell2_meet : iter 50 1879570 = iter 50 16916129 := by
  decide +kernel
/-- Cell 3 at j = 407: u = 11 + 407*16 = 6523, B = 3757330, arrivals 217/217. -/
theorem cell3_arrivals :
    iter 217 3757330 = 1 ∧ iter 217 33815969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3757330 ↔ P 33815969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 142985. -/
theorem cell3_meet : iter 38 3757330 = iter 38 33815969 := by
  decide +kernel
/-- Cell 4 at j = 407: u = 19 + 407*32 = 13043, B = 7512850, arrivals 91/107. -/
theorem cell4_arrivals :
    iter 91 7512850 = 1 ∧ iter 107 67615649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7512850 ↔ P 67615649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 7512850 = iter 106 67615649 := by
  decide +kernel
/-- Cell 5 at j = 407: u = 3 + 407*64 = 26051, B = 15005458, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 15005458 = 1 ∧ iter 108 135049121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15005458 ↔ P 135049121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 2851910. -/
theorem cell5_meet : iter 23 15005458 = iter 23 135049121 := by
  decide +kernel
/-- Cell 6 at j = 407: u = 99 + 407*128 = 52195, B = 30064402, arrivals 109/125. -/
theorem cell6_arrivals :
    iter 109 30064402 = 1 ∧ iter 125 270579617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30064402 ↔ P 270579617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 30064402 = iter 124 270579617 := by
  decide +kernel
/-- Cell 7 at j = 407: u = 35 + 407*256 = 104227, B = 60034834, arrivals 110/80. -/
theorem cell7_arrivals :
    iter 110 60034834 = 1 ∧ iter 80 540313505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60034834 ↔ P 540313505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 60034834 = iter 109 540313505 := by
  decide +kernel
/-- Cell 8 at j = 407: u = 419 + 407*512 = 208803, B = 120270610, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 120270610 = 1 ∧ iter 127 1082435489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120270610 ↔ P 1082435489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 9643394. -/
theorem cell8_meet : iter 29 120270610 = iter 29 1082435489 := by
  decide +kernel
/-- Cell 9 at j = 407: u = 675 + 407*1024 = 417443, B = 240447250, arrivals 66/128. -/
theorem cell9_arrivals :
    iter 66 240447250 = 1 ∧ iter 128 2164025249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240447250 ↔ P 2164025249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 240447250 = iter 127 2164025249 := by
  decide +kernel
/-- Cell 10 at j = 407: u = 163 + 407*2048 = 833699, B = 480210706, arrivals 97/113. -/
theorem cell10_arrivals :
    iter 97 480210706 = 1 ∧ iter 113 4321896353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480210706 ↔ P 4321896353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 112, value 2. -/
theorem cell10_meet : iter 112 480210706 = iter 112 4321896353 := by
  decide +kernel
/-- Cell 11 at j = 407: u = 1187 + 407*4096 = 1668259, B = 960917266, arrivals 225/149. -/
theorem cell11_arrivals :
    iter 225 960917266 = 1 ∧ iter 149 8648255393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960917266 ↔ P 8648255393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 960917266 = iter 224 8648255393 := by
  decide +kernel
/-- Cell 12 at j = 407: u = 7331 + 407*8192 = 3341475, B = 1924689682, arrivals 169/272. -/
theorem cell12_arrivals :
    iter 169 1924689682 = 1 ∧ iter 272 17322207137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1924689682 ↔ P 17322207137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1924689682 ≠ iter k 17322207137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 407: u = 3235 + 407*16384 = 6671523, B = 3842797330, arrivals 197/100. -/
theorem cell13_arrivals :
    iter 197 3842797330 = 1 ∧ iter 100 34585175969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3842797330 ↔ P 34585175969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3842797330 ≠ iter k 34585175969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 407: u = 11427 + 407*32768 = 13348003, B = 7688449810, arrivals 171/152. -/
theorem cell14_arrivals :
    iter 171 7688449810 = 1 ∧ iter 152 69196048289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7688449810 ↔ P 69196048289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7688449810 ≠ iter k 69196048289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 407: u = 27811 + 407*131072 = 53374115, B = 30743490322, arrivals 119/200. -/
theorem cell16_arrivals :
    iter 119 30743490322 = 1 ∧ iter 200 276691412897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30743490322 ↔ P 276691412897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 30743490322 ≠ iter k 276691412897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 407: u = 224419 + 407*262144 = 106917027, B = 61584207634, arrivals 174/128. -/
theorem cell17_arrivals :
    iter 174 61584207634 = 1 ∧ iter 128 554257868705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61584207634 ↔ P 554257868705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 61584207634 = iter 173 554257868705 := by
  decide +kernel
/-- Cell 18 at j = 407: u = 93347 + 407*524288 = 213478563, B = 122963652370, arrivals 148/240. -/
theorem cell18_arrivals :
    iter 148 122963652370 = 1 ∧ iter 240 1106672871329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122963652370 ↔ P 1106672871329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 122963652370 = iter 239 1106672871329 := by
  decide +kernel
/-- Cell 28 at j = 407: u = 409824419 + 407*452984832 = 184774651043, B = 106430199000850, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 106430199000850 = 1 ∧ iter 218 957871791007649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106430199000850 ↔ P 957871791007649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 703945460. -/
theorem cell28_meet : iter 60 106430199000850 = iter 60 957871791007649 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 407: [0, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 468946 ≠ iter k 4220513 ∧
    iter k 1924689682 ≠ iter k 17322207137 ∧
    iter k 3842797330 ≠ iter k 34585175969 ∧
    iter k 7688449810 ≠ iter k 69196048289 ∧
    iter k 30743490322 ≠ iter k 276691412897 :=
  ⟨cell0_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ407
