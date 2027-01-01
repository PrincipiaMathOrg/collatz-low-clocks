set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1892.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1892, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1892 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1892.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1892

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










/-- Cell 0 at j = 1892: u = 0 + 1892*2 = 3784, B = 2179666, arrivals 137/175. -/
theorem cell0_arrivals :
    iter 137 2179666 = 1 ∧ iter 175 19616993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2179666 ↔ P 19616993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2179666 = iter 174 19616993 := by
  decide +kernel
/-- Cell 1 at j = 1892: u = 1 + 1892*4 = 7569, B = 4359826, arrivals 111/100. -/
theorem cell1_arrivals :
    iter 111 4359826 = 1 ∧ iter 100 39238433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4359826 ↔ P 39238433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4359826 ≠ iter k 39238433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1892: u = 7 + 1892*8 = 15143, B = 8722450, arrivals 101/74. -/
theorem cell2_arrivals :
    iter 101 8722450 = 1 ∧ iter 74 78502049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8722450 ↔ P 78502049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8722450 ≠ iter k 78502049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1892: u = 11 + 1892*16 = 30283, B = 17443090, arrivals 178/224. -/
theorem cell3_arrivals :
    iter 178 17443090 = 1 ∧ iter 224 156987809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17443090 ↔ P 156987809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 223, value 2. -/
theorem cell3_meet : iter 223 17443090 = iter 223 156987809 := by
  decide +kernel
/-- Cell 4 at j = 1892: u = 19 + 1892*32 = 60563, B = 34884370, arrivals 76/114. -/
theorem cell4_arrivals :
    iter 76 34884370 = 1 ∧ iter 114 313959329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34884370 ↔ P 313959329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 34884370 = iter 113 313959329 := by
  decide +kernel
/-- Cell 5 at j = 1892: u = 3 + 1892*64 = 121091, B = 69748498, arrivals 218/207. -/
theorem cell5_arrivals :
    iter 218 69748498 = 1 ∧ iter 207 627736481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69748498 ↔ P 627736481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69748498 ≠ iter k 627736481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1892: u = 99 + 1892*128 = 242275, B = 139550482, arrivals 116/181. -/
theorem cell6_arrivals :
    iter 116 139550482 = 1 ∧ iter 181 1255954337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139550482 ↔ P 1255954337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 139550482 ≠ iter k 1255954337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1892: u = 35 + 1892*256 = 484387, B = 279006994, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 279006994 = 1 ∧ iter 106 2511062945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279006994 ↔ P 2511062945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27932204. -/
theorem cell7_meet : iter 16 279006994 = iter 16 2511062945 := by
  decide +kernel
/-- Cell 8 at j = 1892: u = 419 + 1892*512 = 969123, B = 558214930, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 558214930 = 1 ∧ iter 126 5023934369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558214930 ↔ P 5023934369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 8841107. -/
theorem cell8_meet : iter 25 558214930 = iter 25 5023934369 := by
  decide +kernel
/-- Cell 9 at j = 1892: u = 675 + 1892*1024 = 1938083, B = 1116335890, arrivals 92/92. -/
theorem cell9_arrivals :
    iter 92 1116335890 = 1 ∧ iter 92 10047023009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116335890 ↔ P 10047023009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 254889929. -/
theorem cell9_meet : iter 37 1116335890 = iter 37 10047023009 := by
  decide +kernel
/-- Cell 10 at j = 1892: u = 163 + 1892*2048 = 3874979, B = 2231987986, arrivals 109/147. -/
theorem cell10_arrivals :
    iter 109 2231987986 = 1 ∧ iter 147 20087891873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2231987986 ↔ P 20087891873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2231987986 = iter 146 20087891873 := by
  decide +kernel
/-- Cell 11 at j = 1892: u = 1187 + 1892*4096 = 7750819, B = 4464471826, arrivals 186/83. -/
theorem cell11_arrivals :
    iter 186 4464471826 = 1 ∧ iter 83 40180246433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4464471826 ↔ P 40180246433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4464471826 ≠ iter k 40180246433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1892: u = 7331 + 1892*8192 = 15506595, B = 8931798802, arrivals 187/195. -/
theorem cell12_arrivals :
    iter 187 8931798802 = 1 ∧ iter 195 80386189217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8931798802 ↔ P 80386189217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 8931798802 = iter 194 80386189217 := by
  decide +kernel
/-- Cell 13 at j = 1892: u = 3235 + 1892*16384 = 31001763, B = 17857015570, arrivals 158/326. -/
theorem cell13_arrivals :
    iter 158 17857015570 = 1 ∧ iter 326 160713140129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17857015570 ↔ P 160713140129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 325, value 2. -/
theorem cell13_meet : iter 325 17857015570 = iter 325 160713140129 := by
  decide +kernel
/-- Cell 14 at j = 1892: u = 11427 + 1892*32768 = 62008483, B = 35716886290, arrivals 132/159. -/
theorem cell14_arrivals :
    iter 132 35716886290 = 1 ∧ iter 159 321451976609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35716886290 ↔ P 321451976609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35716886290 ≠ iter k 321451976609 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1892: u = 27811 + 1892*131072 = 248016035, B = 142857236242, arrivals 210/115. -/
theorem cell16_arrivals :
    iter 210 142857236242 = 1 ∧ iter 115 1285715126177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142857236242 ↔ P 1285715126177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 142857236242 ≠ iter k 1285715126177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1892: u = 224419 + 1892*262144 = 496200867, B = 285811699474, arrivals 135/135. -/
theorem cell17_arrivals :
    iter 135 285811699474 = 1 ∧ iter 135 2572305295265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285811699474 ↔ P 2572305295265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 112151. -/
theorem cell17_meet : iter 72 285811699474 = iter 72 2572305295265 := by
  decide +kernel
/-- Cell 18 at j = 1892: u = 93347 + 1892*524288 = 992046243, B = 571418636050, arrivals 117/155. -/
theorem cell18_arrivals :
    iter 117 571418636050 = 1 ∧ iter 155 5142767724449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571418636050 ↔ P 5142767724449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2. -/
theorem cell18_meet : iter 154 571418636050 = iter 154 5142767724449 := by
  decide +kernel
/-- Cell 28 at j = 1892: u = 409824419 + 1892*452984832 = 857457126563, B = 493895304900370, arrivals 220/225. -/
theorem cell28_arrivals :
    iter 220 493895304900370 = 1 ∧ iter 225 4445057744103329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493895304900370 ↔ P 4445057744103329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 493895304900370 ≠ iter k 4445057744103329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1892: [1, 2, 5, 6, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4359826 ≠ iter k 39238433 ∧
    iter k 8722450 ≠ iter k 78502049 ∧
    iter k 69748498 ≠ iter k 627736481 ∧
    iter k 139550482 ≠ iter k 1255954337 ∧
    iter k 4464471826 ≠ iter k 40180246433 ∧
    iter k 35716886290 ≠ iter k 321451976609 ∧
    iter k 142857236242 ≠ iter k 1285715126177 ∧
    iter k 493895304900370 ≠ iter k 4445057744103329 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1892
