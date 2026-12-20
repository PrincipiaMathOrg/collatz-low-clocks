set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 815.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 815, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 815 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 815.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ815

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










/-- Cell 0 at j = 815: u = 0 + 815*2 = 1630, B = 938962, arrivals 112/120. -/
theorem cell0_arrivals :
    iter 112 938962 = 1 ∧ iter 120 8450657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938962 ↔ P 8450657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 938962 = iter 119 8450657 := by
  decide +kernel
/-- Cell 1 at j = 815: u = 1 + 815*4 = 3261, B = 1878418, arrivals 40/59. -/
theorem cell1_arrivals :
    iter 40 1878418 = 1 ∧ iter 59 16905761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1878418 ↔ P 16905761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1878418 ≠ iter k 16905761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 815: u = 7 + 815*8 = 6527, B = 3759634, arrivals 76/122. -/
theorem cell2_arrivals :
    iter 76 3759634 = 1 ∧ iter 122 33836705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3759634 ↔ P 33836705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 3759634 = iter 121 33836705 := by
  decide +kernel
/-- Cell 3 at j = 815: u = 11 + 815*16 = 13051, B = 7517458, arrivals 77/180. -/
theorem cell3_arrivals :
    iter 77 7517458 = 1 ∧ iter 180 67657121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7517458 ↔ P 67657121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7517458 ≠ iter k 67657121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 815: u = 19 + 815*32 = 26099, B = 15033106, arrivals 62/62. -/
theorem cell4_arrivals :
    iter 62 15033106 = 1 ∧ iter 62 135297953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15033106 ↔ P 135297953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 4709. -/
theorem cell4_meet : iter 37 15033106 = iter 37 135297953 := by
  decide +kernel
/-- Cell 5 at j = 815: u = 3 + 815*64 = 52163, B = 30045970, arrivals 136/163. -/
theorem cell5_arrivals :
    iter 136 30045970 = 1 ∧ iter 163 270413729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30045970 ↔ P 270413729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30045970 ≠ iter k 270413729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 815: u = 99 + 815*128 = 104419, B = 60145426, arrivals 175/80. -/
theorem cell6_arrivals :
    iter 175 60145426 = 1 ∧ iter 80 541308833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60145426 ↔ P 541308833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 60145426 ≠ iter k 541308833 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 815: u = 35 + 815*256 = 208675, B = 120196882, arrivals 65/65. -/
theorem cell7_arrivals :
    iter 65 120196882 = 1 ∧ iter 65 1081771937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120196882 ↔ P 1081771937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 27074837. -/
theorem cell7_meet : iter 18 120196882 = iter 18 1081771937 := by
  decide +kernel
/-- Cell 8 at j = 815: u = 419 + 815*512 = 417699, B = 240594706, arrivals 147/150. -/
theorem cell8_arrivals :
    iter 147 240594706 = 1 ∧ iter 150 2165352353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240594706 ↔ P 2165352353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 240594706 ≠ iter k 2165352353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 815: u = 675 + 815*1024 = 835235, B = 481095442, arrivals 121/186. -/
theorem cell9_arrivals :
    iter 121 481095442 = 1 ∧ iter 186 4329858977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481095442 ↔ P 4329858977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 481095442 ≠ iter k 4329858977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 815: u = 163 + 815*2048 = 1669283, B = 961507090, arrivals 130/168. -/
theorem cell10_arrivals :
    iter 130 961507090 = 1 ∧ iter 168 8653563809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961507090 ↔ P 8653563809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 961507090 = iter 167 8653563809 := by
  decide +kernel
/-- Cell 11 at j = 815: u = 1187 + 815*4096 = 3339427, B = 1923510034, arrivals 115/169. -/
theorem cell11_arrivals :
    iter 115 1923510034 = 1 ∧ iter 169 17311590305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1923510034 ↔ P 17311590305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 1923510034 = iter 168 17311590305 := by
  decide +kernel
/-- Cell 12 at j = 815: u = 7331 + 815*8192 = 6683811, B = 3849875218, arrivals 170/170. -/
theorem cell12_arrivals :
    iter 170 3849875218 = 1 ∧ iter 170 34648876961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3849875218 ↔ P 34648876961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 38. -/
theorem cell12_meet : iter 155 3849875218 = iter 155 34648876961 := by
  decide +kernel
/-- Cell 13 at j = 815: u = 3235 + 815*16384 = 13356195, B = 7693168402, arrivals 101/228. -/
theorem cell13_arrivals :
    iter 101 7693168402 = 1 ∧ iter 228 69238515617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7693168402 ↔ P 69238515617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7693168402 ≠ iter k 69238515617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 815: u = 11427 + 815*32768 = 26717347, B = 15389191954, arrivals 102/102. -/
theorem cell14_arrivals :
    iter 102 15389191954 = 1 ∧ iter 102 138502727585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15389191954 ↔ P 138502727585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 69, value 434780. -/
theorem cell14_meet : iter 69 15389191954 = iter 69 138502727585 := by
  decide +kernel
/-- Cell 16 at j = 815: u = 27811 + 815*131072 = 106851491, B = 61546458898, arrivals 147/204. -/
theorem cell16_arrivals :
    iter 147 61546458898 = 1 ∧ iter 204 553918130081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61546458898 ↔ P 553918130081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 61546458898 ≠ iter k 553918130081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 815: u = 224419 + 815*262144 = 213871779, B = 123190144786, arrivals 148/148. -/
theorem cell17_arrivals :
    iter 148 123190144786 = 1 ∧ iter 148 1108711303073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123190144786 ↔ P 1108711303073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 4069397. -/
theorem cell17_meet : iter 45 123190144786 = iter 45 1108711303073 := by
  decide +kernel
/-- Cell 18 at j = 815: u = 93347 + 815*524288 = 427388067, B = 246175526674, arrivals 206/195. -/
theorem cell18_arrivals :
    iter 206 246175526674 = 1 ∧ iter 195 2215579740065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246175526674 ↔ P 2215579740065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 246175526674 ≠ iter k 2215579740065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 815: u = 409824419 + 815*452984832 = 369592462499, B = 212885258399506, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 212885258399506 = 1 ∧ iter 265 1915967325595553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212885258399506 ↔ P 1915967325595553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 145, value 322589. -/
theorem cell28_meet : iter 145 212885258399506 = iter 145 1915967325595553 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 815: [1, 3, 5, 6, 8, 9, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1878418 ≠ iter k 16905761 ∧
    iter k 7517458 ≠ iter k 67657121 ∧
    iter k 30045970 ≠ iter k 270413729 ∧
    iter k 60145426 ≠ iter k 541308833 ∧
    iter k 240594706 ≠ iter k 2165352353 ∧
    iter k 481095442 ≠ iter k 4329858977 ∧
    iter k 7693168402 ≠ iter k 69238515617 ∧
    iter k 61546458898 ≠ iter k 553918130081 ∧
    iter k 246175526674 ≠ iter k 2215579740065 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ815
