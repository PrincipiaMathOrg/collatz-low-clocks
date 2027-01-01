set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3733.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3733, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3733 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3733.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3733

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










/-- Cell 0 at j = 3733: u = 0 + 3733*2 = 7466, B = 4300498, arrivals 57/119. -/
theorem cell0_arrivals :
    iter 57 4300498 = 1 ∧ iter 119 38704481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4300498 ↔ P 38704481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4300498 = iter 118 38704481 := by
  decide +kernel
/-- Cell 1 at j = 3733: u = 1 + 3733*4 = 14933, B = 8601490, arrivals 93/196. -/
theorem cell1_arrivals :
    iter 93 8601490 = 1 ∧ iter 196 77413409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8601490 ↔ P 77413409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8601490 ≠ iter k 77413409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3733: u = 7 + 3733*8 = 29871, B = 17205778, arrivals 83/197. -/
theorem cell2_arrivals :
    iter 83 17205778 = 1 ∧ iter 197 154852001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17205778 ↔ P 154852001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 17205778 = iter 196 154852001 := by
  decide +kernel
/-- Cell 3 at j = 3733: u = 11 + 3733*16 = 59739, B = 34409746, arrivals 87/95. -/
theorem cell3_arrivals :
    iter 87 34409746 = 1 ∧ iter 95 309687713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34409746 ↔ P 309687713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 34409746 = iter 94 309687713 := by
  decide +kernel
/-- Cell 4 at j = 3733: u = 19 + 3733*32 = 119475, B = 68817682, arrivals 199/218. -/
theorem cell4_arrivals :
    iter 199 68817682 = 1 ∧ iter 218 619359137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68817682 ↔ P 619359137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68817682 ≠ iter k 619359137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3733: u = 3 + 3733*64 = 238915, B = 137615122, arrivals 73/73. -/
theorem cell5_arrivals :
    iter 73 137615122 = 1 ∧ iter 73 1238536097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137615122 ↔ P 1238536097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 1656983. -/
theorem cell5_meet : iter 46 137615122 = iter 46 1238536097 := by
  decide +kernel
/-- Cell 6 at j = 3733: u = 99 + 3733*128 = 477923, B = 275283730, arrivals 98/136. -/
theorem cell6_arrivals :
    iter 98 275283730 = 1 ∧ iter 136 2477553569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275283730 ↔ P 2477553569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 275283730 = iter 135 2477553569 := by
  decide +kernel
/-- Cell 7 at j = 3733: u = 35 + 3733*256 = 955683, B = 550473490, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 550473490 = 1 ∧ iter 137 4954261409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550473490 ↔ P 4954261409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 38837. -/
theorem cell7_meet : iter 55 550473490 = iter 55 4954261409 := by
  decide +kernel
/-- Cell 8 at j = 3733: u = 419 + 3733*512 = 1911715, B = 1101147922, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1101147922 = 1 ∧ iter 146 9910331297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101147922 ↔ P 9910331297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 46507133. -/
theorem cell8_meet : iter 22 1101147922 = iter 22 9910331297 := by
  decide +kernel
/-- Cell 9 at j = 3733: u = 675 + 3733*1024 = 3823267, B = 2202201874, arrivals 147/101. -/
theorem cell9_arrivals :
    iter 147 2202201874 = 1 ∧ iter 101 19819816865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2202201874 ↔ P 19819816865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2202201874 = iter 146 19819816865 := by
  decide +kernel
/-- Cell 10 at j = 3733: u = 163 + 3733*2048 = 7645347, B = 4403719954, arrivals 140/167. -/
theorem cell10_arrivals :
    iter 140 4403719954 = 1 ∧ iter 167 39633479585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4403719954 ↔ P 39633479585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4403719954 ≠ iter k 39633479585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3733: u = 1187 + 3733*4096 = 15291555, B = 8807935762, arrivals 103/141. -/
theorem cell11_arrivals :
    iter 103 8807935762 = 1 ∧ iter 141 79271421857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8807935762 ↔ P 79271421857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8807935762 = iter 140 79271421857 := by
  decide +kernel
/-- Cell 12 at j = 3733: u = 7331 + 3733*8192 = 30588067, B = 17618726674, arrivals 207/142. -/
theorem cell12_arrivals :
    iter 207 17618726674 = 1 ∧ iter 142 158568540065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17618726674 ↔ P 158568540065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17618726674 ≠ iter k 158568540065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3733: u = 3235 + 3733*16384 = 61164707, B = 35230871314, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 35230871314 = 1 ∧ iter 132 317077841825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35230871314 ↔ P 317077841825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 62210. -/
theorem cell13_meet : iter 73 35230871314 = iter 73 317077841825 := by
  decide +kernel
/-- Cell 14 at j = 3733: u = 11427 + 3733*32768 = 122334371, B = 70464597778, arrivals 133/106. -/
theorem cell14_arrivals :
    iter 133 70464597778 = 1 ∧ iter 106 634181380001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70464597778 ↔ P 634181380001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70464597778 ≠ iter k 634181380001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3733: u = 27811 + 3733*131072 = 489319587, B = 281848082194, arrivals 135/211. -/
theorem cell16_arrivals :
    iter 135 281848082194 = 1 ∧ iter 211 2536632739745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281848082194 ↔ P 2536632739745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 281848082194 = iter 210 2536632739745 := by
  decide +kernel
/-- Cell 17 at j = 3733: u = 224419 + 3733*262144 = 978807971, B = 563793391378, arrivals 239/155. -/
theorem cell17_arrivals :
    iter 239 563793391378 = 1 ∧ iter 155 5074140522401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563793391378 ↔ P 5074140522401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 563793391378 = iter 238 5074140522401 := by
  decide +kernel
/-- Cell 18 at j = 3733: u = 93347 + 3733*524288 = 1957260451, B = 1127382019858, arrivals 137/194. -/
theorem cell18_arrivals :
    iter 137 1127382019858 = 1 ∧ iter 194 10146438178721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127382019858 ↔ P 10146438178721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1127382019858 ≠ iter k 10146438178721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3733: u = 409824419 + 3733*452984832 = 1691402202275, B = 974247668510482, arrivals 142/245. -/
theorem cell28_arrivals :
    iter 142 974247668510482 = 1 ∧ iter 245 8768229016594337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974247668510482 ↔ P 8768229016594337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 974247668510482 ≠ iter k 8768229016594337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3733: [1, 4, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8601490 ≠ iter k 77413409 ∧
    iter k 68817682 ≠ iter k 619359137 ∧
    iter k 4403719954 ≠ iter k 39633479585 ∧
    iter k 17618726674 ≠ iter k 158568540065 ∧
    iter k 70464597778 ≠ iter k 634181380001 ∧
    iter k 1127382019858 ≠ iter k 10146438178721 ∧
    iter k 974247668510482 ≠ iter k 8768229016594337 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3733
