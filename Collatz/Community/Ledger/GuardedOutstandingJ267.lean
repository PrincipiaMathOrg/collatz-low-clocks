set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 267.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 267, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 267 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 267.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ267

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










/-- Cell 0 at j = 267: u = 0 + 267*2 = 534, B = 307666, arrivals 112/107. -/
theorem cell0_arrivals :
    iter 112 307666 = 1 ∧ iter 107 2768993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307666 ↔ P 2768993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 307666 ≠ iter k 2768993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 267: u = 1 + 267*4 = 1069, B = 615826, arrivals 67/59. -/
theorem cell1_arrivals :
    iter 67 615826 = 1 ∧ iter 59 5542433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615826 ↔ P 5542433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 2. -/
theorem cell1_meet : iter 66 615826 = iter 66 5542433 := by
  decide +kernel
/-- Cell 2 at j = 267: u = 7 + 267*8 = 2143, B = 1234450, arrivals 125/95. -/
theorem cell2_arrivals :
    iter 125 1234450 = 1 ∧ iter 95 11110049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234450 ↔ P 11110049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 1234450 = iter 124 11110049 := by
  decide +kernel
/-- Cell 3 at j = 267: u = 11 + 267*16 = 4283, B = 2467090, arrivals 96/110. -/
theorem cell3_arrivals :
    iter 96 2467090 = 1 ∧ iter 110 22203809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2467090 ↔ P 22203809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 2467090 = iter 109 22203809 := by
  decide +kernel
/-- Cell 4 at j = 267: u = 19 + 267*32 = 8563, B = 4932370, arrivals 59/127. -/
theorem cell4_arrivals :
    iter 59 4932370 = 1 ∧ iter 127 44391329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4932370 ↔ P 44391329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 4932370 = iter 126 44391329 := by
  decide +kernel
/-- Cell 5 at j = 267: u = 3 + 267*64 = 17091, B = 9844498, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 9844498 = 1 ∧ iter 155 88600481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9844498 ↔ P 88600481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 948278. -/
theorem cell5_meet : iter 43 9844498 = iter 43 88600481 := by
  decide +kernel
/-- Cell 6 at j = 267: u = 99 + 267*128 = 34275, B = 19742482, arrivals 175/137. -/
theorem cell6_arrivals :
    iter 175 19742482 = 1 ∧ iter 137 177682337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19742482 ↔ P 177682337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 19742482 = iter 174 177682337 := by
  decide +kernel
/-- Cell 7 at j = 267: u = 35 + 267*256 = 68387, B = 39390994, arrivals 114/119. -/
theorem cell7_arrivals :
    iter 114 39390994 = 1 ∧ iter 119 354518945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39390994 ↔ P 354518945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 39390994 ≠ iter k 354518945 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 267: u = 419 + 267*512 = 137123, B = 78982930, arrivals 82/115. -/
theorem cell8_arrivals :
    iter 82 78982930 = 1 ∧ iter 115 710846369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78982930 ↔ P 710846369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 78982930 ≠ iter k 710846369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 267: u = 675 + 267*1024 = 274083, B = 157871890, arrivals 116/102. -/
theorem cell9_arrivals :
    iter 116 157871890 = 1 ∧ iter 102 1420847009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157871890 ↔ P 1420847009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 157871890 = iter 115 1420847009 := by
  decide +kernel
/-- Cell 10 at j = 267: u = 163 + 267*2048 = 546979, B = 315059986, arrivals 117/117. -/
theorem cell10_arrivals :
    iter 117 315059986 = 1 ∧ iter 117 2835539873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315059986 ↔ P 2835539873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 1505. -/
theorem cell10_meet : iter 89 315059986 = iter 89 2835539873 := by
  decide +kernel
/-- Cell 11 at j = 267: u = 1187 + 267*4096 = 1094819, B = 630615826, arrivals 161/118. -/
theorem cell11_arrivals :
    iter 161 630615826 = 1 ∧ iter 118 5675542433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630615826 ↔ P 5675542433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 630615826 ≠ iter k 5675542433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 267: u = 7331 + 267*8192 = 2194595, B = 1264086802, arrivals 143/135. -/
theorem cell12_arrivals :
    iter 143 1264086802 = 1 ∧ iter 135 11376781217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264086802 ↔ P 11376781217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 1264086802 = iter 142 11376781217 := by
  decide +kernel
/-- Cell 13 at j = 267: u = 3235 + 267*16384 = 4377763, B = 2521591570, arrivals 163/190. -/
theorem cell13_arrivals :
    iter 163 2521591570 = 1 ∧ iter 190 22694324129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2521591570 ↔ P 22694324129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2521591570 ≠ iter k 22694324129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 267: u = 11427 + 267*32768 = 8760483, B = 5046038290, arrivals 137/210. -/
theorem cell14_arrivals :
    iter 137 5046038290 = 1 ∧ iter 210 45414344609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5046038290 ↔ P 45414344609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5046038290 ≠ iter k 45414344609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 267: u = 27811 + 267*131072 = 35024035, B = 20173844242, arrivals 123/166. -/
theorem cell16_arrivals :
    iter 123 20173844242 = 1 ∧ iter 166 181564598177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20173844242 ↔ P 181564598177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 20173844242 ≠ iter k 181564598177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 267: u = 224419 + 267*262144 = 70216867, B = 40444915474, arrivals 124/232. -/
theorem cell17_arrivals :
    iter 124 40444915474 = 1 ∧ iter 232 364004239265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40444915474 ↔ P 364004239265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 40444915474 = iter 231 364004239265 := by
  decide +kernel
/-- Cell 18 at j = 267: u = 93347 + 267*524288 = 140078243, B = 80685068050, arrivals 141/233. -/
theorem cell18_arrivals :
    iter 141 80685068050 = 1 ∧ iter 233 726165612449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80685068050 ↔ P 726165612449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 80685068050 = iter 232 726165612449 := by
  decide +kernel
/-- Cell 28 at j = 267: u = 409824419 + 267*452984832 = 121356774563, B = 69901502148370, arrivals 200/303. -/
theorem cell28_arrivals :
    iter 200 69901502148370 = 1 ∧ iter 303 629113519335329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69901502148370 ↔ P 629113519335329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 69901502148370 ≠ iter k 629113519335329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 267: [0, 7, 8, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 307666 ≠ iter k 2768993 ∧
    iter k 39390994 ≠ iter k 354518945 ∧
    iter k 78982930 ≠ iter k 710846369 ∧
    iter k 630615826 ≠ iter k 5675542433 ∧
    iter k 2521591570 ≠ iter k 22694324129 ∧
    iter k 5046038290 ≠ iter k 45414344609 ∧
    iter k 20173844242 ≠ iter k 181564598177 ∧
    iter k 69901502148370 ≠ iter k 629113519335329 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ267
