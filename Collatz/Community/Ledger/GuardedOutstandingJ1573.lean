set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1573.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1573, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1573 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1573.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1573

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










/-- Cell 0 at j = 1573: u = 0 + 1573*2 = 3146, B = 1812178, arrivals 97/159. -/
theorem cell0_arrivals :
    iter 97 1812178 = 1 ∧ iter 159 16309601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812178 ↔ P 16309601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 158, value 2. -/
theorem cell0_meet : iter 158 1812178 = iter 158 16309601 := by
  decide +kernel
/-- Cell 1 at j = 1573: u = 1 + 1573*4 = 6293, B = 3624850, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 3624850 = 1 ∧ iter 79 32623649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3624850 ↔ P 32623649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 4313. -/
theorem cell1_meet : iter 43 3624850 = iter 43 32623649 := by
  decide +kernel
/-- Cell 2 at j = 1573: u = 7 + 1573*8 = 12591, B = 7252498, arrivals 107/134. -/
theorem cell2_arrivals :
    iter 107 7252498 = 1 ∧ iter 134 65272481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7252498 ↔ P 65272481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7252498 ≠ iter k 65272481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1573: u = 11 + 1573*16 = 25179, B = 14503186, arrivals 81/81. -/
theorem cell3_arrivals :
    iter 81 14503186 = 1 ∧ iter 81 130528673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14503186 ↔ P 130528673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 2756450. -/
theorem cell3_meet : iter 23 14503186 = iter 23 130528673 := by
  decide +kernel
/-- Cell 4 at j = 1573: u = 19 + 1573*32 = 50355, B = 29004562, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 29004562 = 1 ∧ iter 101 261041057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29004562 ↔ P 261041057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 80, value 7877. -/
theorem cell4_meet : iter 80 29004562 = iter 80 261041057 := by
  decide +kernel
/-- Cell 5 at j = 1573: u = 3 + 1573*64 = 100675, B = 57988882, arrivals 137/175. -/
theorem cell5_arrivals :
    iter 137 57988882 = 1 ∧ iter 175 521899937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57988882 ↔ P 521899937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 174, value 2. -/
theorem cell5_meet : iter 174 57988882 = iter 174 521899937 := by
  decide +kernel
/-- Cell 6 at j = 1573: u = 99 + 1573*128 = 201443, B = 116031250, arrivals 241/100. -/
theorem cell6_arrivals :
    iter 241 116031250 = 1 ∧ iter 100 1044281249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116031250 ↔ P 1044281249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 116031250 ≠ iter k 1044281249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1573: u = 35 + 1573*256 = 402723, B = 231968530, arrivals 139/69. -/
theorem cell7_arrivals :
    iter 139 231968530 = 1 ∧ iter 69 2087716769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231968530 ↔ P 2087716769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 138, value 2. -/
theorem cell7_meet : iter 138 231968530 = iter 138 2087716769 := by
  decide +kernel
/-- Cell 8 at j = 1573: u = 419 + 1573*512 = 805795, B = 464138002, arrivals 235/140. -/
theorem cell8_arrivals :
    iter 235 464138002 = 1 ∧ iter 140 4177242017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464138002 ↔ P 4177242017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 464138002 ≠ iter k 4177242017 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1573: u = 675 + 1573*1024 = 1611427, B = 928182034, arrivals 103/141. -/
theorem cell9_arrivals :
    iter 103 928182034 = 1 ∧ iter 141 8353638305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928182034 ↔ P 8353638305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 928182034 = iter 140 8353638305 := by
  decide +kernel
/-- Cell 10 at j = 1573: u = 163 + 1573*2048 = 3221667, B = 1855680274, arrivals 169/169. -/
theorem cell10_arrivals :
    iter 169 1855680274 = 1 ∧ iter 169 16701122465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855680274 ↔ P 16701122465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 23860172. -/
theorem cell10_meet : iter 57 1855680274 = iter 57 16701122465 := by
  decide +kernel
/-- Cell 11 at j = 1573: u = 1187 + 1573*4096 = 6444195, B = 3711856402, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 3711856402 = 1 ∧ iter 143 33406707617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3711856402 ↔ P 33406707617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 883829. -/
theorem cell11_meet : iter 58 3711856402 = iter 58 33406707617 := by
  decide +kernel
/-- Cell 12 at j = 1573: u = 7331 + 1573*8192 = 12893347, B = 7426567954, arrivals 163/201. -/
theorem cell12_arrivals :
    iter 163 7426567954 = 1 ∧ iter 201 66839111585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7426567954 ↔ P 66839111585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7426567954 = iter 200 66839111585 := by
  decide +kernel
/-- Cell 13 at j = 1573: u = 3235 + 1573*16384 = 25775267, B = 14846553874, arrivals 164/145. -/
theorem cell13_arrivals :
    iter 164 14846553874 = 1 ∧ iter 145 133618984865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14846553874 ↔ P 133618984865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14846553874 ≠ iter k 133618984865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1573: u = 11427 + 1573*32768 = 51555491, B = 29695962898, arrivals 173/173. -/
theorem cell14_arrivals :
    iter 173 29695962898 = 1 ∧ iter 173 267263666081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29695962898 ↔ P 267263666081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 211887434. -/
theorem cell14_meet : iter 42 29695962898 = iter 42 267263666081 := by
  decide +kernel
/-- Cell 16 at j = 1573: u = 27811 + 1573*131072 = 206204067, B = 118773542674, arrivals 167/186. -/
theorem cell16_arrivals :
    iter 167 118773542674 = 1 ∧ iter 186 1068961884065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118773542674 ↔ P 1068961884065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 118773542674 ≠ iter k 1068961884065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1573: u = 224419 + 1573*262144 = 412576931, B = 237644312338, arrivals 149/206. -/
theorem cell17_arrivals :
    iter 149 237644312338 = 1 ∧ iter 206 2138798811041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237644312338 ↔ P 2138798811041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 237644312338 ≠ iter k 2138798811041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1573: u = 93347 + 1573*524288 = 824798371, B = 475083861778, arrivals 104/169. -/
theorem cell18_arrivals :
    iter 104 475083861778 = 1 ∧ iter 169 4275754756001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475083861778 ↔ P 4275754756001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 475083861778 ≠ iter k 4275754756001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1573: u = 409824419 + 1573*452984832 = 712954965155, B = 410662059929362, arrivals 239/250. -/
theorem cell28_arrivals :
    iter 239 410662059929362 = 1 ∧ iter 250 3695958539364257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410662059929362 ↔ P 3695958539364257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 410662059929362 ≠ iter k 3695958539364257 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1573: [2, 6, 8, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7252498 ≠ iter k 65272481 ∧
    iter k 116031250 ≠ iter k 1044281249 ∧
    iter k 464138002 ≠ iter k 4177242017 ∧
    iter k 14846553874 ≠ iter k 133618984865 ∧
    iter k 118773542674 ≠ iter k 1068961884065 ∧
    iter k 237644312338 ≠ iter k 2138798811041 ∧
    iter k 475083861778 ≠ iter k 4275754756001 ∧
    iter k 410662059929362 ≠ iter k 3695958539364257 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1573
