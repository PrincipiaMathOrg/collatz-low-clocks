set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2465.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2465, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2465 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2465.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2465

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










/-- Cell 0 at j = 2465: u = 0 + 2465*2 = 4930, B = 2839762, arrivals 74/85. -/
theorem cell0_arrivals :
    iter 74 2839762 = 1 ∧ iter 85 25557857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2839762 ↔ P 25557857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2839762 ≠ iter k 25557857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2465: u = 1 + 2465*4 = 9861, B = 5680018, arrivals 75/70. -/
theorem cell1_arrivals :
    iter 75 5680018 = 1 ∧ iter 70 51120161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5680018 ↔ P 51120161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5680018 ≠ iter k 51120161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2465: u = 7 + 2465*8 = 19727, B = 11362834, arrivals 87/71. -/
theorem cell2_arrivals :
    iter 87 11362834 = 1 ∧ iter 71 102265505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11362834 ↔ P 102265505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 2. -/
theorem cell2_meet : iter 86 11362834 = iter 86 102265505 := by
  decide +kernel
/-- Cell 3 at j = 2465: u = 11 + 2465*16 = 39451, B = 22723858, arrivals 88/107. -/
theorem cell3_arrivals :
    iter 88 22723858 = 1 ∧ iter 107 204514721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22723858 ↔ P 204514721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22723858 ≠ iter k 204514721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2465: u = 19 + 2465*32 = 78899, B = 45445906, arrivals 78/89. -/
theorem cell4_arrivals :
    iter 78 45445906 = 1 ∧ iter 89 409013153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45445906 ↔ P 409013153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45445906 ≠ iter k 409013153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2465: u = 3 + 2465*64 = 157763, B = 90871570, arrivals 163/90. -/
theorem cell5_arrivals :
    iter 163 90871570 = 1 ∧ iter 90 817844129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90871570 ↔ P 817844129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90871570 ≠ iter k 817844129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2465: u = 99 + 2465*128 = 315619, B = 181796626, arrivals 159/99. -/
theorem cell6_arrivals :
    iter 159 181796626 = 1 ∧ iter 99 1636169633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181796626 ↔ P 1636169633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 181796626 = iter 158 1636169633 := by
  decide +kernel
/-- Cell 7 at j = 2465: u = 35 + 2465*256 = 631075, B = 363499282, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 363499282 = 1 ∧ iter 165 3271493537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363499282 ↔ P 3271493537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 54586460. -/
theorem cell7_meet : iter 17 363499282 = iter 17 3271493537 := by
  decide +kernel
/-- Cell 8 at j = 2465: u = 419 + 2465*512 = 1262499, B = 727199506, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 727199506 = 1 ∧ iter 166 6544795553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727199506 ↔ P 6544795553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 92140112. -/
theorem cell8_meet : iter 22 727199506 = iter 22 6544795553 := by
  decide +kernel
/-- Cell 9 at j = 2465: u = 675 + 2465*1024 = 2524835, B = 1454305042, arrivals 102/205. -/
theorem cell9_arrivals :
    iter 102 1454305042 = 1 ∧ iter 205 13088745377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1454305042 ↔ P 13088745377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1454305042 ≠ iter k 13088745377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2465: u = 163 + 2465*2048 = 5048483, B = 2907926290, arrivals 95/206. -/
theorem cell10_arrivals :
    iter 95 2907926290 = 1 ∧ iter 206 26171336609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2907926290 ↔ P 26171336609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2907926290 ≠ iter k 26171336609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2465: u = 1187 + 2465*4096 = 10097827, B = 5816348434, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 5816348434 = 1 ∧ iter 115 52347135905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5816348434 ↔ P 52347135905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 701912. -/
theorem cell11_meet : iter 78 5816348434 = iter 78 52347135905 := by
  decide +kernel
/-- Cell 12 at j = 2465: u = 7331 + 2465*8192 = 20200611, B = 11635552018, arrivals 181/235. -/
theorem cell12_arrivals :
    iter 181 11635552018 = 1 ∧ iter 235 104719968161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11635552018 ↔ P 104719968161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 11635552018 = iter 234 104719968161 := by
  decide +kernel
/-- Cell 13 at j = 2465: u = 3235 + 2465*16384 = 40389795, B = 23264522002, arrivals 98/98. -/
theorem cell13_arrivals :
    iter 98 23264522002 = 1 ∧ iter 98 209380698017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23264522002 ↔ P 209380698017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 51, value 2917928. -/
theorem cell13_meet : iter 51 23264522002 = iter 51 209380698017 := by
  decide +kernel
/-- Cell 14 at j = 2465: u = 11427 + 2465*32768 = 80784547, B = 46531899154, arrivals 191/256. -/
theorem cell14_arrivals :
    iter 191 46531899154 = 1 ∧ iter 256 418787092385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46531899154 ↔ P 418787092385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46531899154 ≠ iter k 418787092385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2465: u = 27811 + 2465*131072 = 323120291, B = 186117287698, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 186117287698 = 1 ∧ iter 193 1675055589281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186117287698 ↔ P 1675055589281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 58293074. -/
theorem cell16_meet : iter 37 186117287698 = iter 37 1675055589281 := by
  decide +kernel
/-- Cell 17 at j = 2465: u = 224419 + 2465*262144 = 646409379, B = 372331802386, arrivals 118/167. -/
theorem cell17_arrivals :
    iter 118 372331802386 = 1 ∧ iter 167 3350986221473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372331802386 ↔ P 3350986221473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 372331802386 ≠ iter k 3350986221473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2465: u = 93347 + 2465*524288 = 1292463267, B = 744458841874, arrivals 195/171. -/
theorem cell18_arrivals :
    iter 195 744458841874 = 1 ∧ iter 171 6700129576865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744458841874 ↔ P 6700129576865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 744458841874 = iter 194 6700129576865 := by
  decide +kernel
/-- Cell 28 at j = 2465: u = 409824419 + 2465*452984832 = 1117017435299, B = 643402042732306, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 643402042732306 = 1 ∧ iter 181 5790618384590753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643402042732306 ↔ P 5790618384590753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 1120805552. -/
theorem cell28_meet : iter 54 643402042732306 = iter 54 5790618384590753 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2465: [0, 1, 3, 4, 5, 9, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2839762 ≠ iter k 25557857 ∧
    iter k 5680018 ≠ iter k 51120161 ∧
    iter k 22723858 ≠ iter k 204514721 ∧
    iter k 45445906 ≠ iter k 409013153 ∧
    iter k 90871570 ≠ iter k 817844129 ∧
    iter k 1454305042 ≠ iter k 13088745377 ∧
    iter k 2907926290 ≠ iter k 26171336609 ∧
    iter k 46531899154 ≠ iter k 418787092385 ∧
    iter k 372331802386 ≠ iter k 3350986221473 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2465
