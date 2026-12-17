set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 480.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 480, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 480 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 480.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ480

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










/-- Cell 0 at j = 480: u = 0 + 480*2 = 960, B = 553042, arrivals 154/135. -/
theorem cell0_arrivals :
    iter 154 553042 = 1 ∧ iter 135 4977377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553042 ↔ P 4977377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 553042 ≠ iter k 4977377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 480: u = 1 + 480*4 = 1921, B = 1106578, arrivals 44/71. -/
theorem cell1_arrivals :
    iter 44 1106578 = 1 ∧ iter 71 9959201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106578 ↔ P 9959201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1106578 ≠ iter k 9959201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 480: u = 7 + 480*8 = 3847, B = 2215954, arrivals 118/80. -/
theorem cell2_arrivals :
    iter 118 2215954 = 1 ∧ iter 80 19943585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2215954 ↔ P 19943585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 2215954 = iter 117 19943585 := by
  decide +kernel
/-- Cell 3 at j = 480: u = 11 + 480*16 = 7691, B = 4430098, arrivals 119/81. -/
theorem cell3_arrivals :
    iter 119 4430098 = 1 ∧ iter 81 39870881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4430098 ↔ P 39870881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 4430098 = iter 118 39870881 := by
  decide +kernel
/-- Cell 4 at j = 480: u = 19 + 480*32 = 15379, B = 8858386, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 8858386 = 1 ∧ iter 96 79725473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8858386 ↔ P 79725473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 74, value 1901. -/
theorem cell4_meet : iter 74 8858386 = iter 74 79725473 := by
  decide +kernel
/-- Cell 5 at j = 480: u = 3 + 480*64 = 30723, B = 17696530, arrivals 83/159. -/
theorem cell5_arrivals :
    iter 83 17696530 = 1 ∧ iter 159 159268769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17696530 ↔ P 159268769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 17696530 = iter 158 159268769 := by
  decide +kernel
/-- Cell 6 at j = 480: u = 99 + 480*128 = 61539, B = 35446546, arrivals 84/122. -/
theorem cell6_arrivals :
    iter 84 35446546 = 1 ∧ iter 122 319018913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35446546 ↔ P 319018913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 35446546 = iter 121 319018913 := by
  decide +kernel
/-- Cell 7 at j = 480: u = 35 + 480*256 = 122915, B = 70799122, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 70799122 = 1 ∧ iter 161 637192097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70799122 ↔ P 637192097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7087907. -/
theorem cell7_meet : iter 16 70799122 = iter 16 637192097 := by
  decide +kernel
/-- Cell 8 at j = 480: u = 419 + 480*512 = 246179, B = 141799186, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 141799186 = 1 ∧ iter 132 1276192673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141799186 ↔ P 1276192673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 10646948. -/
theorem cell8_meet : iter 18 141799186 = iter 18 1276192673 := by
  decide +kernel
/-- Cell 9 at j = 480: u = 675 + 480*1024 = 492195, B = 283504402, arrivals 163/117. -/
theorem cell9_arrivals :
    iter 163 283504402 = 1 ∧ iter 117 2551539617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283504402 ↔ P 2551539617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 283504402 = iter 162 2551539617 := by
  decide +kernel
/-- Cell 10 at j = 480: u = 163 + 480*2048 = 983203, B = 566325010, arrivals 164/137. -/
theorem cell10_arrivals :
    iter 164 566325010 = 1 ∧ iter 137 5096925089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566325010 ↔ P 5096925089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 566325010 ≠ iter k 5096925089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 480: u = 1187 + 480*4096 = 1967267, B = 1133145874, arrivals 192/70. -/
theorem cell11_arrivals :
    iter 192 1133145874 = 1 ∧ iter 70 10198312865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133145874 ↔ P 10198312865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 191, value 2. -/
theorem cell11_meet : iter 191 1133145874 = iter 191 10198312865 := by
  decide +kernel
/-- Cell 12 at j = 480: u = 7331 + 480*8192 = 3939491, B = 2269146898, arrivals 166/104. -/
theorem cell12_arrivals :
    iter 166 2269146898 = 1 ∧ iter 104 20422322081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2269146898 ↔ P 20422322081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 2269146898 = iter 165 20422322081 := by
  decide +kernel
/-- Cell 13 at j = 480: u = 3235 + 480*16384 = 7867555, B = 4531711762, arrivals 213/189. -/
theorem cell13_arrivals :
    iter 213 4531711762 = 1 ∧ iter 189 40785405857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4531711762 ↔ P 40785405857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 4531711762 = iter 212 40785405857 := by
  decide +kernel
/-- Cell 14 at j = 480: u = 11427 + 480*32768 = 15740067, B = 9066278674, arrivals 233/130. -/
theorem cell14_arrivals :
    iter 233 9066278674 = 1 ∧ iter 130 81596508065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9066278674 ↔ P 81596508065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9066278674 ≠ iter k 81596508065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 480: u = 27811 + 480*131072 = 62942371, B = 36254805778, arrivals 132/140. -/
theorem cell16_arrivals :
    iter 132 36254805778 = 1 ∧ iter 140 326293252001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36254805778 ↔ P 326293252001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 139, value 2. -/
theorem cell16_meet : iter 139 36254805778 = iter 139 326293252001 := by
  decide +kernel
/-- Cell 17 at j = 480: u = 224419 + 480*262144 = 126053539, B = 72606838546, arrivals 141/141. -/
theorem cell17_arrivals :
    iter 141 72606838546 = 1 ∧ iter 141 653461546913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72606838546 ↔ P 653461546913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 118, value 344. -/
theorem cell17_meet : iter 118 72606838546 = iter 118 653461546913 := by
  decide +kernel
/-- Cell 18 at j = 480: u = 93347 + 480*524288 = 251751587, B = 145008914194, arrivals 180/115. -/
theorem cell18_arrivals :
    iter 180 145008914194 = 1 ∧ iter 115 1305080227745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145008914194 ↔ P 1305080227745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 145008914194 ≠ iter k 1305080227745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 480: u = 409824419 + 480*452984832 = 217842543779, B = 125477305216786, arrivals 131/215. -/
theorem cell28_arrivals :
    iter 131 125477305216786 = 1 ∧ iter 215 1129295746951073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125477305216786 ↔ P 1129295746951073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 125477305216786 = iter 214 1129295746951073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 480: [0, 1, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 553042 ≠ iter k 4977377 ∧
    iter k 1106578 ≠ iter k 9959201 ∧
    iter k 566325010 ≠ iter k 5096925089 ∧
    iter k 9066278674 ≠ iter k 81596508065 ∧
    iter k 145008914194 ≠ iter k 1305080227745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ480
