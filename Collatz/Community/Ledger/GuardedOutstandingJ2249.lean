set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2249.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2249, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2249 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2249.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2249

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










/-- Cell 0 at j = 2249: u = 0 + 2249*2 = 4498, B = 2590930, arrivals 123/180. -/
theorem cell0_arrivals :
    iter 123 2590930 = 1 ∧ iter 180 23318369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2590930 ↔ P 23318369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2590930 ≠ iter k 23318369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2249: u = 1 + 2249*4 = 8997, B = 5182354, arrivals 189/70. -/
theorem cell1_arrivals :
    iter 189 5182354 = 1 ∧ iter 70 46641185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5182354 ↔ P 46641185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5182354 ≠ iter k 46641185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2249: u = 7 + 2249*8 = 17999, B = 10367506, arrivals 120/144. -/
theorem cell2_arrivals :
    iter 120 10367506 = 1 ∧ iter 144 93307553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10367506 ↔ P 93307553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10367506 = iter 143 93307553 := by
  decide +kernel
/-- Cell 3 at j = 2249: u = 11 + 2249*16 = 35995, B = 20733202, arrivals 202/72. -/
theorem cell3_arrivals :
    iter 202 20733202 = 1 ∧ iter 72 186598817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20733202 ↔ P 186598817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 201, value 2. -/
theorem cell3_meet : iter 201 20733202 = iter 201 186598817 := by
  decide +kernel
/-- Cell 4 at j = 2249: u = 19 + 2249*32 = 71987, B = 41464594, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 41464594 = 1 ∧ iter 157 373181345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41464594 ↔ P 373181345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 13298654. -/
theorem cell4_meet : iter 27 41464594 = iter 27 373181345 := by
  decide +kernel
/-- Cell 5 at j = 2249: u = 3 + 2249*64 = 143939, B = 82908946, arrivals 147/147. -/
theorem cell5_arrivals :
    iter 147 82908946 = 1 ∧ iter 147 746180513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82908946 ↔ P 746180513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 21010025. -/
theorem cell5_meet : iter 21 82908946 = iter 21 746180513 := by
  decide +kernel
/-- Cell 6 at j = 2249: u = 99 + 2249*128 = 287971, B = 165871378, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 165871378 = 1 ∧ iter 148 1492842401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165871378 ↔ P 1492842401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 28022402. -/
theorem cell6_meet : iter 20 165871378 = iter 20 1492842401 := by
  decide +kernel
/-- Cell 7 at j = 2249: u = 35 + 2249*256 = 575779, B = 331648786, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 331648786 = 1 ∧ iter 130 2984839073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331648786 ↔ P 2984839073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 49803491. -/
theorem cell7_meet : iter 17 331648786 = iter 17 2984839073 := by
  decide +kernel
/-- Cell 8 at j = 2249: u = 419 + 2249*512 = 1151907, B = 663498514, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 663498514 = 1 ∧ iter 104 5971486625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663498514 ↔ P 5971486625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 37363934. -/
theorem cell8_meet : iter 20 663498514 = iter 20 5971486625 := by
  decide +kernel
/-- Cell 9 at j = 2249: u = 675 + 2249*1024 = 2303651, B = 1326903058, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 1326903058 = 1 ∧ iter 113 11942127521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1326903058 ↔ P 11942127521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 37361288. -/
theorem cell9_meet : iter 21 1326903058 = iter 21 11942127521 := by
  decide +kernel
/-- Cell 10 at j = 2249: u = 163 + 2249*2048 = 4606115, B = 2653122322, arrivals 114/217. -/
theorem cell10_arrivals :
    iter 114 2653122322 = 1 ∧ iter 217 23878100897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2653122322 ↔ P 23878100897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2653122322 ≠ iter k 23878100897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2249: u = 1187 + 2249*4096 = 9213091, B = 5306740498, arrivals 199/180. -/
theorem cell11_arrivals :
    iter 199 5306740498 = 1 ∧ iter 180 47760664481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5306740498 ↔ P 47760664481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5306740498 ≠ iter k 47760664481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2249: u = 7331 + 2249*8192 = 18431139, B = 10616336146, arrivals 108/200. -/
theorem cell12_arrivals :
    iter 108 10616336146 = 1 ∧ iter 200 95547025313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10616336146 ↔ P 95547025313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 10616336146 = iter 199 95547025313 := by
  decide +kernel
/-- Cell 13 at j = 2249: u = 3235 + 2249*16384 = 36850851, B = 21226090258, arrivals 201/117. -/
theorem cell13_arrivals :
    iter 201 21226090258 = 1 ∧ iter 117 191034812321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21226090258 ↔ P 191034812321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21226090258 = iter 200 191034812321 := by
  decide +kernel
/-- Cell 14 at j = 2249: u = 11427 + 2249*32768 = 73706659, B = 42455035666, arrivals 132/183. -/
theorem cell14_arrivals :
    iter 132 42455035666 = 1 ∧ iter 183 382095320993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42455035666 ↔ P 382095320993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42455035666 ≠ iter k 382095320993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2249: u = 27811 + 2249*131072 = 294808739, B = 169809833746, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 169809833746 = 1 ∧ iter 139 1528288503713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169809833746 ↔ P 1528288503713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 84332. -/
theorem cell16_meet : iter 78 169809833746 = iter 78 1528288503713 := by
  decide +kernel
/-- Cell 17 at j = 2249: u = 224419 + 2249*262144 = 589786275, B = 339716894482, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 339716894482 = 1 ∧ iter 167 3057452050337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339716894482 ↔ P 3057452050337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 1138799. -/
theorem cell17_meet : iter 80 339716894482 = iter 80 3057452050337 := by
  decide +kernel
/-- Cell 18 at j = 2249: u = 93347 + 2249*524288 = 1179217059, B = 679229026066, arrivals 122/152. -/
theorem cell18_arrivals :
    iter 122 679229026066 = 1 ∧ iter 152 6113061234593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679229026066 ↔ P 6113061234593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 679229026066 = iter 151 6113061234593 := by
  decide +kernel
/-- Cell 28 at j = 2249: u = 409824419 + 2249*452984832 = 1019172711587, B = 587043481874194, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 587043481874194 = 1 ∧ iter 222 5283391336867745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587043481874194 ↔ P 5283391336867745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 41416474871. -/
theorem cell28_meet : iter 55 587043481874194 = iter 55 5283391336867745 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2249: [0, 1, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2590930 ≠ iter k 23318369 ∧
    iter k 5182354 ≠ iter k 46641185 ∧
    iter k 2653122322 ≠ iter k 23878100897 ∧
    iter k 5306740498 ≠ iter k 47760664481 ∧
    iter k 42455035666 ≠ iter k 382095320993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2249
