set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 76.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 76, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 76 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 76.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ76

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










/-- Cell 0 at j = 76: u = 0 + 76*2 = 152, B = 87634, arrivals 145/145. -/
theorem cell0_arrivals :
    iter 145 87634 = 1 ∧ iter 145 788705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87634 ↔ P 788705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 2855. -/
theorem cell0_meet : iter 62 87634 = iter 62 788705 := by
  decide +kernel
/-- Cell 1 at j = 76: u = 1 + 76*4 = 305, B = 175762, arrivals 84/70. -/
theorem cell1_arrivals :
    iter 84 175762 = 1 ∧ iter 70 1581857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175762 ↔ P 1581857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 175762 = iter 83 1581857 := by
  decide +kernel
/-- Cell 2 at j = 76: u = 7 + 76*8 = 615, B = 354322, arrivals 52/136. -/
theorem cell2_arrivals :
    iter 52 354322 = 1 ∧ iter 136 3188897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354322 ↔ P 3188897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 354322 = iter 135 3188897 := by
  decide +kernel
/-- Cell 3 at j = 76: u = 11 + 76*16 = 1227, B = 706834, arrivals 102/99. -/
theorem cell3_arrivals :
    iter 102 706834 = 1 ∧ iter 99 6361505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706834 ↔ P 6361505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 706834 ≠ iter k 6361505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 76: u = 19 + 76*32 = 2451, B = 1411858, arrivals 73/73. -/
theorem cell4_arrivals :
    iter 73 1411858 = 1 ∧ iter 73 12706721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1411858 ↔ P 12706721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 1991. -/
theorem cell4_meet : iter 38 1411858 = iter 38 12706721 := by
  decide +kernel
/-- Cell 5 at j = 76: u = 3 + 76*64 = 4867, B = 2803474, arrivals 88/74. -/
theorem cell5_arrivals :
    iter 88 2803474 = 1 ∧ iter 74 25231265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2803474 ↔ P 25231265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 2. -/
theorem cell5_meet : iter 87 2803474 = iter 87 25231265 := by
  decide +kernel
/-- Cell 6 at j = 76: u = 99 + 76*128 = 9827, B = 5660434, arrivals 78/75. -/
theorem cell6_arrivals :
    iter 78 5660434 = 1 ∧ iter 75 50943905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5660434 ↔ P 50943905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 5660434 ≠ iter k 50943905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 76: u = 35 + 76*256 = 19491, B = 11226898, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 11226898 = 1 ∧ iter 106 101042081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11226898 ↔ P 101042081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1123958. -/
theorem cell7_meet : iter 16 11226898 = iter 16 101042081 := by
  decide +kernel
/-- Cell 8 at j = 76: u = 419 + 76*512 = 39331, B = 22654738, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 22654738 = 1 ∧ iter 77 203892641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22654738 ↔ P 203892641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 62, value 38. -/
theorem cell8_meet : iter 62 22654738 = iter 62 203892641 := by
  decide +kernel
/-- Cell 9 at j = 76: u = 675 + 76*1024 = 78499, B = 45215506, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 45215506 = 1 ∧ iter 105 406939553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45215506 ↔ P 406939553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 75530. -/
theorem cell9_meet : iter 33 45215506 = iter 33 406939553 := by
  decide +kernel
/-- Cell 10 at j = 76: u = 163 + 76*2048 = 155811, B = 89747218, arrivals 155/125. -/
theorem cell10_arrivals :
    iter 155 89747218 = 1 ∧ iter 125 807724961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89747218 ↔ P 807724961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 89747218 = iter 154 807724961 := by
  decide +kernel
/-- Cell 11 at j = 76: u = 1187 + 76*4096 = 312483, B = 179990290, arrivals 126/110. -/
theorem cell11_arrivals :
    iter 126 179990290 = 1 ∧ iter 110 1619912609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179990290 ↔ P 1619912609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 125, value 2. -/
theorem cell11_meet : iter 125 179990290 = iter 125 1619912609 := by
  decide +kernel
/-- Cell 12 at j = 76: u = 7331 + 76*8192 = 629923, B = 362835730, arrivals 146/146. -/
theorem cell12_arrivals :
    iter 146 362835730 = 1 ∧ iter 146 3265521569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362835730 ↔ P 3265521569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 105, value 4682. -/
theorem cell12_meet : iter 105 362835730 = iter 105 3265521569 := by
  decide +kernel
/-- Cell 13 at j = 76: u = 3235 + 76*16384 = 1248419, B = 719089426, arrivals 96/185. -/
theorem cell13_arrivals :
    iter 96 719089426 = 1 ∧ iter 185 6471804833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719089426 ↔ P 6471804833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 719089426 ≠ iter k 6471804833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 76: u = 11427 + 76*32768 = 2501795, B = 1441034002, arrivals 186/113. -/
theorem cell14_arrivals :
    iter 186 1441034002 = 1 ∧ iter 113 12969306017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1441034002 ↔ P 12969306017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1441034002 ≠ iter k 12969306017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 76: u = 27811 + 76*131072 = 9989283, B = 5753827090, arrivals 99/188. -/
theorem cell16_arrivals :
    iter 99 5753827090 = 1 ∧ iter 188 51784443809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5753827090 ↔ P 51784443809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 5753827090 ≠ iter k 51784443809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 76: u = 224419 + 76*262144 = 20147363, B = 11604881170, arrivals 86/143. -/
theorem cell17_arrivals :
    iter 86 11604881170 = 1 ∧ iter 143 104443930529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11604881170 ↔ P 104443930529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 11604881170 ≠ iter k 104443930529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 76: u = 93347 + 76*524288 = 39939235, B = 23004999442, arrivals 171/209. -/
theorem cell18_arrivals :
    iter 171 23004999442 = 1 ∧ iter 209 207044994977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23004999442 ↔ P 207044994977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 23004999442 = iter 208 207044994977 := by
  decide +kernel
/-- Cell 28 at j = 76: u = 409824419 + 76*452984832 = 34836671651, B = 20065922871058, arrivals 271/149. -/
theorem cell28_arrivals :
    iter 271 20065922871058 = 1 ∧ iter 149 180593305839521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20065922871058 ↔ P 180593305839521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 20065922871058 = iter 270 180593305839521 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 76: [3, 6, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 706834 ≠ iter k 6361505 ∧
    iter k 5660434 ≠ iter k 50943905 ∧
    iter k 719089426 ≠ iter k 6471804833 ∧
    iter k 1441034002 ≠ iter k 12969306017 ∧
    iter k 5753827090 ≠ iter k 51784443809 ∧
    iter k 11604881170 ≠ iter k 104443930529 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ76
