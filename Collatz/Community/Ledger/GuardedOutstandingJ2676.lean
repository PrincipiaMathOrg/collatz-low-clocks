set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2676.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2676, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2676 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2676.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2676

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










/-- Cell 0 at j = 2676: u = 0 + 2676*2 = 5352, B = 3082834, arrivals 90/155. -/
theorem cell0_arrivals :
    iter 90 3082834 = 1 ∧ iter 155 27745505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3082834 ↔ P 27745505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3082834 ≠ iter k 27745505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2676: u = 1 + 2676*4 = 10705, B = 6166162, arrivals 129/129. -/
theorem cell1_arrivals :
    iter 129 6166162 = 1 ∧ iter 129 55495457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6166162 ↔ P 55495457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 47. -/
theorem cell1_meet : iter 63 6166162 = iter 63 55495457 := by
  decide +kernel
/-- Cell 2 at j = 2676: u = 7 + 2676*8 = 21415, B = 12335122, arrivals 103/233. -/
theorem cell2_arrivals :
    iter 103 12335122 = 1 ∧ iter 233 111016097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12335122 ↔ P 111016097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 232, value 2. -/
theorem cell2_meet : iter 232 12335122 = iter 232 111016097 := by
  decide +kernel
/-- Cell 3 at j = 2676: u = 11 + 2676*16 = 42827, B = 24668434, arrivals 169/169. -/
theorem cell3_arrivals :
    iter 169 24668434 = 1 ∧ iter 169 222015905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24668434 ↔ P 222015905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 79, value 4466. -/
theorem cell3_meet : iter 79 24668434 = iter 79 222015905 := by
  decide +kernel
/-- Cell 4 at j = 2676: u = 19 + 2676*32 = 85651, B = 49335058, arrivals 227/124. -/
theorem cell4_arrivals :
    iter 227 49335058 = 1 ∧ iter 124 444015521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49335058 ↔ P 444015521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49335058 ≠ iter k 444015521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2676: u = 3 + 2676*64 = 171267, B = 98649874, arrivals 79/114. -/
theorem cell5_arrivals :
    iter 79 98649874 = 1 ∧ iter 114 887848865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98649874 ↔ P 887848865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98649874 ≠ iter k 887848865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2676: u = 99 + 2676*128 = 342627, B = 197353234, arrivals 134/96. -/
theorem cell6_arrivals :
    iter 134 197353234 = 1 ∧ iter 96 1776179105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197353234 ↔ P 1776179105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 197353234 = iter 133 1776179105 := by
  decide +kernel
/-- Cell 7 at j = 2676: u = 35 + 2676*256 = 685091, B = 394612498, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 394612498 = 1 ∧ iter 97 3551512481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394612498 ↔ P 3551512481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39505808. -/
theorem cell7_meet : iter 16 394612498 = iter 16 3551512481 := by
  decide +kernel
/-- Cell 8 at j = 2676: u = 419 + 2676*512 = 1370531, B = 789425938, arrivals 155/193. -/
theorem cell8_arrivals :
    iter 155 789425938 = 1 ∧ iter 193 7104833441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789425938 ↔ P 7104833441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 192, value 2. -/
theorem cell8_meet : iter 192 789425938 = iter 192 7104833441 := by
  decide +kernel
/-- Cell 9 at j = 2676: u = 675 + 2676*1024 = 2740899, B = 1578757906, arrivals 286/167. -/
theorem cell9_arrivals :
    iter 286 1578757906 = 1 ∧ iter 167 14208821153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1578757906 ↔ P 14208821153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1578757906 ≠ iter k 14208821153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2676: u = 163 + 2676*2048 = 5480611, B = 3156832018, arrivals 138/306. -/
theorem cell10_arrivals :
    iter 138 3156832018 = 1 ∧ iter 306 28411488161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3156832018 ↔ P 28411488161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 305, value 2. -/
theorem cell10_meet : iter 305 3156832018 = iter 305 28411488161 := by
  decide +kernel
/-- Cell 11 at j = 2676: u = 1187 + 2676*4096 = 10962083, B = 6314159890, arrivals 307/307. -/
theorem cell11_arrivals :
    iter 307 6314159890 = 1 ∧ iter 307 56827439009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6314159890 ↔ P 56827439009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 66669851. -/
theorem cell11_meet : iter 24 6314159890 = iter 24 56827439009 := by
  decide +kernel
/-- Cell 12 at j = 2676: u = 7331 + 2676*8192 = 21929123, B = 12631174930, arrivals 105/178. -/
theorem cell12_arrivals :
    iter 105 12631174930 = 1 ∧ iter 178 113680574369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12631174930 ↔ P 113680574369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12631174930 ≠ iter k 113680574369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2676: u = 3235 + 2676*16384 = 43846819, B = 25255767826, arrivals 133/141. -/
theorem cell13_arrivals :
    iter 133 25255767826 = 1 ∧ iter 141 227301910433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25255767826 ↔ P 227301910433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 140, value 2. -/
theorem cell13_meet : iter 140 25255767826 = iter 140 227301910433 := by
  decide +kernel
/-- Cell 14 at j = 2676: u = 11427 + 2676*32768 = 87698595, B = 50514390802, arrivals 226/207. -/
theorem cell14_arrivals :
    iter 226 50514390802 = 1 ∧ iter 207 454629517217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50514390802 ↔ P 454629517217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50514390802 ≠ iter k 454629517217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2676: u = 27811 + 2676*131072 = 350776483, B = 202047254290, arrivals 106/171. -/
theorem cell16_arrivals :
    iter 106 202047254290 = 1 ∧ iter 171 1818425288609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202047254290 ↔ P 1818425288609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 202047254290 ≠ iter k 1818425288609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2676: u = 224419 + 2676*262144 = 701721763, B = 404191735570, arrivals 110/210. -/
theorem cell17_arrivals :
    iter 110 404191735570 = 1 ∧ iter 210 3637725620129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404191735570 ↔ P 3637725620129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 404191735570 = iter 209 3637725620129 := by
  decide +kernel
/-- Cell 18 at j = 2676: u = 93347 + 2676*524288 = 1403088035, B = 808178708242, arrivals 249/249. -/
theorem cell18_arrivals :
    iter 249 808178708242 = 1 ∧ iter 249 7273608374177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808178708242 ↔ P 7273608374177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 5345417. -/
theorem cell18_meet : iter 60 808178708242 = iter 60 7273608374177 := by
  decide +kernel
/-- Cell 28 at j = 2676: u = 409824419 + 2676*452984832 = 1212597234851, B = 698456007274258, arrivals 262/146. -/
theorem cell28_arrivals :
    iter 262 698456007274258 = 1 ∧ iter 146 6286104065468321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698456007274258 ↔ P 6286104065468321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 261, value 2. -/
theorem cell28_meet : iter 261 698456007274258 = iter 261 6286104065468321 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2676: [0, 4, 5, 9, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3082834 ≠ iter k 27745505 ∧
    iter k 49335058 ≠ iter k 444015521 ∧
    iter k 98649874 ≠ iter k 887848865 ∧
    iter k 1578757906 ≠ iter k 14208821153 ∧
    iter k 12631174930 ≠ iter k 113680574369 ∧
    iter k 50514390802 ≠ iter k 454629517217 ∧
    iter k 202047254290 ≠ iter k 1818425288609 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2676
