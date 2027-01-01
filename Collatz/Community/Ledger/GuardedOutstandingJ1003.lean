set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1003.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1003, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1003 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1003.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1003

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










/-- Cell 0 at j = 1003: u = 0 + 1003*2 = 2006, B = 1155538, arrivals 106/209. -/
theorem cell0_arrivals :
    iter 106 1155538 = 1 ∧ iter 209 10399841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155538 ↔ P 10399841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1155538 ≠ iter k 10399841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1003: u = 1 + 1003*4 = 4013, B = 2311570, arrivals 37/72. -/
theorem cell1_arrivals :
    iter 37 2311570 = 1 ∧ iter 72 20804129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2311570 ↔ P 20804129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2311570 ≠ iter k 20804129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1003: u = 7 + 1003*8 = 8031, B = 4625938, arrivals 92/108. -/
theorem cell2_arrivals :
    iter 92 4625938 = 1 ∧ iter 108 41633441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4625938 ↔ P 41633441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4625938 = iter 107 41633441 := by
  decide +kernel
/-- Cell 3 at j = 1003: u = 11 + 1003*16 = 16059, B = 9250066, arrivals 74/139. -/
theorem cell3_arrivals :
    iter 74 9250066 = 1 ∧ iter 139 83250593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9250066 ↔ P 83250593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9250066 ≠ iter k 83250593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1003: u = 19 + 1003*32 = 32115, B = 18498322, arrivals 129/213. -/
theorem cell4_arrivals :
    iter 129 18498322 = 1 ∧ iter 213 166484897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18498322 ↔ P 166484897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 212, value 2. -/
theorem cell4_meet : iter 212 18498322 = iter 212 166484897 := by
  decide +kernel
/-- Cell 5 at j = 1003: u = 3 + 1003*64 = 64195, B = 36976402, arrivals 92/111. -/
theorem cell5_arrivals :
    iter 92 36976402 = 1 ∧ iter 111 332787617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36976402 ↔ P 332787617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36976402 ≠ iter k 332787617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1003: u = 99 + 1003*128 = 128483, B = 74006290, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 74006290 = 1 ∧ iter 96 666056609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74006290 ↔ P 666056609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 55694. -/
theorem cell6_meet : iter 50 74006290 = iter 50 666056609 := by
  decide +kernel
/-- Cell 7 at j = 1003: u = 35 + 1003*256 = 256803, B = 147918610, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 147918610 = 1 ∧ iter 94 1331267489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147918610 ↔ P 1331267489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 74968355. -/
theorem cell7_meet : iter 20 147918610 = iter 20 1331267489 := by
  decide +kernel
/-- Cell 8 at j = 1003: u = 419 + 1003*512 = 513955, B = 296038162, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 296038162 = 1 ∧ iter 152 2664343457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296038162 ↔ P 2664343457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 16898402. -/
theorem cell8_meet : iter 39 296038162 = iter 39 2664343457 := by
  decide +kernel
/-- Cell 9 at j = 1003: u = 675 + 1003*1024 = 1027747, B = 591982354, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 591982354 = 1 ∧ iter 115 5327841185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591982354 ↔ P 5327841185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 556238. -/
theorem cell9_meet : iter 37 591982354 = iter 37 5327841185 := by
  decide +kernel
/-- Cell 10 at j = 1003: u = 163 + 1003*2048 = 2054307, B = 1183280914, arrivals 130/116. -/
theorem cell10_arrivals :
    iter 130 1183280914 = 1 ∧ iter 116 10649528225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183280914 ↔ P 10649528225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 1183280914 = iter 129 10649528225 := by
  decide +kernel
/-- Cell 11 at j = 1003: u = 1187 + 1003*4096 = 4109475, B = 2367057682, arrivals 147/155. -/
theorem cell11_arrivals :
    iter 147 2367057682 = 1 ∧ iter 155 21303519137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2367057682 ↔ P 21303519137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 2367057682 = iter 154 21303519137 := by
  decide +kernel
/-- Cell 12 at j = 1003: u = 7331 + 1003*8192 = 8223907, B = 4736970514, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 4736970514 = 1 ∧ iter 118 42632734625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4736970514 ↔ P 42632734625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 37, value 13352834. -/
theorem cell12_meet : iter 37 4736970514 = iter 37 42632734625 := by
  decide +kernel
/-- Cell 13 at j = 1003: u = 3235 + 1003*16384 = 16436387, B = 9467358994, arrivals 222/195. -/
theorem cell13_arrivals :
    iter 222 9467358994 = 1 ∧ iter 195 85206230945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9467358994 ↔ P 85206230945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9467358994 ≠ iter k 85206230945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1003: u = 11427 + 1003*32768 = 32877731, B = 18937573138, arrivals 120/166. -/
theorem cell14_arrivals :
    iter 120 18937573138 = 1 ∧ iter 166 170438158241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18937573138 ↔ P 170438158241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 18937573138 = iter 165 170438158241 := by
  decide +kernel
/-- Cell 16 at j = 1003: u = 27811 + 1003*131072 = 131493027, B = 75739983634, arrivals 225/103. -/
theorem cell16_arrivals :
    iter 225 75739983634 = 1 ∧ iter 103 681659852705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75739983634 ↔ P 681659852705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 224, value 2. -/
theorem cell16_meet : iter 224 75739983634 = iter 224 681659852705 := by
  decide +kernel
/-- Cell 17 at j = 1003: u = 224419 + 1003*262144 = 263154851, B = 151577194258, arrivals 172/310. -/
theorem cell17_arrivals :
    iter 172 151577194258 = 1 ∧ iter 310 1364194748321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151577194258 ↔ P 1364194748321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 309, value 2. -/
theorem cell17_meet : iter 309 151577194258 = iter 309 1364194748321 := by
  decide +kernel
/-- Cell 18 at j = 1003: u = 93347 + 1003*524288 = 525954211, B = 302949625618, arrivals 162/138. -/
theorem cell18_arrivals :
    iter 162 302949625618 = 1 ∧ iter 138 2726546630561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302949625618 ↔ P 2726546630561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 302949625618 = iter 161 2726546630561 := by
  decide +kernel
/-- Cell 28 at j = 1003: u = 409824419 + 1003*452984832 = 454753610915, B = 261938079887122, arrivals 259/270. -/
theorem cell28_arrivals :
    iter 259 261938079887122 = 1 ∧ iter 270 2357442718984097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261938079887122 ↔ P 2357442718984097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 261938079887122 ≠ iter k 2357442718984097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1003: [0, 1, 3, 5, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1155538 ≠ iter k 10399841 ∧
    iter k 2311570 ≠ iter k 20804129 ∧
    iter k 9250066 ≠ iter k 83250593 ∧
    iter k 36976402 ≠ iter k 332787617 ∧
    iter k 9467358994 ≠ iter k 85206230945 ∧
    iter k 261938079887122 ≠ iter k 2357442718984097 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1003
