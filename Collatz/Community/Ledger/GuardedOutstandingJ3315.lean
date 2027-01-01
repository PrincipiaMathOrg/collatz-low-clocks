set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3315.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3315, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3315 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3315.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3315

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










/-- Cell 0 at j = 3315: u = 0 + 3315*2 = 6630, B = 3818962, arrivals 141/87. -/
theorem cell0_arrivals :
    iter 141 3818962 = 1 ∧ iter 87 34370657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3818962 ↔ P 34370657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3818962 = iter 140 34370657 := by
  decide +kernel
/-- Cell 1 at j = 3315: u = 1 + 3315*4 = 13261, B = 7638418, arrivals 85/104. -/
theorem cell1_arrivals :
    iter 85 7638418 = 1 ∧ iter 104 68745761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7638418 ↔ P 68745761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7638418 ≠ iter k 68745761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3315: u = 7 + 3315*8 = 26527, B = 15279634, arrivals 105/105. -/
theorem cell2_arrivals :
    iter 105 15279634 = 1 ∧ iter 105 137516705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15279634 ↔ P 137516705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 692. -/
theorem cell2_meet : iter 81 15279634 = iter 81 137516705 := by
  decide +kernel
/-- Cell 3 at j = 3315: u = 11 + 3315*16 = 53051, B = 30557458, arrivals 90/106. -/
theorem cell3_arrivals :
    iter 90 30557458 = 1 ∧ iter 106 275017121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30557458 ↔ P 275017121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 30557458 = iter 105 275017121 := by
  decide +kernel
/-- Cell 4 at j = 3315: u = 19 + 3315*32 = 106099, B = 61113106, arrivals 91/145. -/
theorem cell4_arrivals :
    iter 91 61113106 = 1 ∧ iter 145 550017953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61113106 ↔ P 550017953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 61113106 = iter 144 550017953 := by
  decide +kernel
/-- Cell 5 at j = 3315: u = 3 + 3315*64 = 212163, B = 122205970, arrivals 146/241. -/
theorem cell5_arrivals :
    iter 146 122205970 = 1 ∧ iter 241 1099853729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122205970 ↔ P 1099853729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122205970 ≠ iter k 1099853729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3315: u = 99 + 3315*128 = 424419, B = 244465426, arrivals 147/109. -/
theorem cell6_arrivals :
    iter 147 244465426 = 1 ∧ iter 109 2200188833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244465426 ↔ P 2200188833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 244465426 = iter 146 2200188833 := by
  decide +kernel
/-- Cell 7 at j = 3315: u = 35 + 3315*256 = 848675, B = 488836882, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 488836882 = 1 ∧ iter 167 4399531937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488836882 ↔ P 4399531937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 165168740. -/
theorem cell7_meet : iter 19 488836882 = iter 19 4399531937 := by
  decide +kernel
/-- Cell 8 at j = 3315: u = 419 + 3315*512 = 1697699, B = 977874706, arrivals 111/149. -/
theorem cell8_arrivals :
    iter 111 977874706 = 1 ∧ iter 149 8800872353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977874706 ↔ P 8800872353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 977874706 = iter 148 8800872353 := by
  decide +kernel
/-- Cell 9 at j = 3315: u = 675 + 3315*1024 = 3395235, B = 1955655442, arrivals 93/215. -/
theorem cell9_arrivals :
    iter 93 1955655442 = 1 ∧ iter 215 17600898977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1955655442 ↔ P 17600898977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 1955655442 = iter 214 17600898977 := by
  decide +kernel
/-- Cell 10 at j = 3315: u = 163 + 3315*2048 = 6789283, B = 3910627090, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 3910627090 = 1 ∧ iter 97 35195643809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3910627090 ↔ P 35195643809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 30656. -/
theorem cell10_meet : iter 55 3910627090 = iter 55 35195643809 := by
  decide +kernel
/-- Cell 11 at j = 3315: u = 1187 + 3315*4096 = 13579427, B = 7821750034, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 7821750034 = 1 ∧ iter 114 70395750305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7821750034 ↔ P 70395750305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 232805. -/
theorem cell11_meet : iter 61 7821750034 = iter 61 70395750305 := by
  decide +kernel
/-- Cell 12 at j = 3315: u = 7331 + 3315*8192 = 27163811, B = 15646355218, arrivals 115/180. -/
theorem cell12_arrivals :
    iter 115 15646355218 = 1 ∧ iter 180 140817196961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15646355218 ↔ P 140817196961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15646355218 ≠ iter k 140817196961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3315: u = 3235 + 3315*16384 = 54316195, B = 31286128402, arrivals 303/154. -/
theorem cell13_arrivals :
    iter 303 31286128402 = 1 ∧ iter 154 281575155617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31286128402 ↔ P 281575155617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31286128402 ≠ iter k 281575155617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3315: u = 11427 + 3315*32768 = 108637347, B = 62575111954, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 62575111954 = 1 ∧ iter 155 563176007585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62575111954 ↔ P 563176007585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 101. -/
theorem cell14_meet : iter 137 62575111954 = iter 137 563176007585 := by
  decide +kernel
/-- Cell 16 at j = 3315: u = 27811 + 3315*131072 = 434531491, B = 250290138898, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 250290138898 = 1 ∧ iter 157 2252611250081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250290138898 ↔ P 2252611250081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 529148720. -/
theorem cell16_meet : iter 39 250290138898 = iter 39 2252611250081 := by
  decide +kernel
/-- Cell 17 at j = 3315: u = 224419 + 3315*262144 = 869231779, B = 500677504786, arrivals 261/120. -/
theorem cell17_arrivals :
    iter 261 500677504786 = 1 ∧ iter 120 4506097543073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500677504786 ↔ P 4506097543073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 500677504786 ≠ iter k 4506097543073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3315: u = 93347 + 3315*524288 = 1738108067, B = 1001150246674, arrivals 178/262. -/
theorem cell18_arrivals :
    iter 178 1001150246674 = 1 ∧ iter 262 9010352220065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001150246674 ↔ P 9010352220065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1001150246674 = iter 261 9010352220065 := by
  decide +kernel
/-- Cell 28 at j = 3315: u = 409824419 + 3315*452984832 = 1502054542499, B = 865183416479506, arrivals 126/305. -/
theorem cell28_arrivals :
    iter 126 865183416479506 = 1 ∧ iter 305 7786650748315553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865183416479506 ↔ P 7786650748315553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 865183416479506 ≠ iter k 7786650748315553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3315: [1, 5, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7638418 ≠ iter k 68745761 ∧
    iter k 122205970 ≠ iter k 1099853729 ∧
    iter k 15646355218 ≠ iter k 140817196961 ∧
    iter k 31286128402 ≠ iter k 281575155617 ∧
    iter k 500677504786 ≠ iter k 4506097543073 ∧
    iter k 865183416479506 ≠ iter k 7786650748315553 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3315
