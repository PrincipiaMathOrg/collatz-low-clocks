set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 67.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 67, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 67 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 67.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ67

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










/-- Cell 0 at j = 67: u = 0 + 67*2 = 134, B = 77266, arrivals 75/148. -/
theorem cell0_arrivals :
    iter 75 77266 = 1 ∧ iter 148 695393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77266 ↔ P 695393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 77266 ≠ iter k 695393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 67: u = 1 + 67*4 = 269, B = 155026, arrivals 103/73. -/
theorem cell1_arrivals :
    iter 103 155026 = 1 ∧ iter 73 1395233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155026 ↔ P 1395233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 155026 = iter 102 1395233 := by
  decide +kernel
/-- Cell 2 at j = 67: u = 7 + 67*8 = 543, B = 312850, arrivals 74/104. -/
theorem cell2_arrivals :
    iter 74 312850 = 1 ∧ iter 104 2815649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312850 ↔ P 2815649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 312850 = iter 103 2815649 := by
  decide +kernel
/-- Cell 3 at j = 67: u = 11 + 67*16 = 1083, B = 623890, arrivals 178/89. -/
theorem cell3_arrivals :
    iter 178 623890 = 1 ∧ iter 89 5615009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623890 ↔ P 5615009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 623890 ≠ iter k 5615009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 67: u = 19 + 67*32 = 2163, B = 1245970, arrivals 76/152. -/
theorem cell4_arrivals :
    iter 76 1245970 = 1 ∧ iter 152 11213729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245970 ↔ P 11213729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 1245970 = iter 151 11213729 := by
  decide +kernel
/-- Cell 5 at j = 67: u = 3 + 67*64 = 4291, B = 2471698, arrivals 134/153. -/
theorem cell5_arrivals :
    iter 134 2471698 = 1 ∧ iter 153 22245281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2471698 ↔ P 22245281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2471698 ≠ iter k 22245281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 67: u = 99 + 67*128 = 8675, B = 4996882, arrivals 78/78. -/
theorem cell6_arrivals :
    iter 78 4996882 = 1 ∧ iter 78 44971937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4996882 ↔ P 44971937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 4232. -/
theorem cell6_meet : iter 53 4996882 = iter 53 44971937 := by
  decide +kernel
/-- Cell 7 at j = 67: u = 35 + 67*256 = 17187, B = 9899794, arrivals 155/201. -/
theorem cell7_arrivals :
    iter 155 9899794 = 1 ∧ iter 201 89098145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9899794 ↔ P 89098145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 9899794 = iter 200 89098145 := by
  decide +kernel
/-- Cell 8 at j = 67: u = 419 + 67*512 = 34723, B = 20000530, arrivals 94/118. -/
theorem cell8_arrivals :
    iter 94 20000530 = 1 ∧ iter 118 180004769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20000530 ↔ P 180004769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 117, value 2. -/
theorem cell8_meet : iter 117 20000530 = iter 117 180004769 := by
  decide +kernel
/-- Cell 9 at j = 67: u = 675 + 67*1024 = 69283, B = 39907090, arrivals 119/184. -/
theorem cell9_arrivals :
    iter 119 39907090 = 1 ∧ iter 184 359163809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39907090 ↔ P 359163809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 39907090 ≠ iter k 359163809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 67: u = 163 + 67*2048 = 137379, B = 79130386, arrivals 158/158. -/
theorem cell10_arrivals :
    iter 158 79130386 = 1 ∧ iter 158 712173473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79130386 ↔ P 712173473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 99137. -/
theorem cell10_meet : iter 35 79130386 = iter 35 712173473 := by
  decide +kernel
/-- Cell 11 at j = 67: u = 1187 + 67*4096 = 275619, B = 158756626, arrivals 102/243. -/
theorem cell11_arrivals :
    iter 102 158756626 = 1 ∧ iter 243 1428809633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158756626 ↔ P 1428809633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 158756626 ≠ iter k 1428809633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 67: u = 7331 + 67*8192 = 556195, B = 320368402, arrivals 84/225. -/
theorem cell12_arrivals :
    iter 84 320368402 = 1 ∧ iter 225 2883315617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320368402 ↔ P 2883315617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 320368402 ≠ iter k 2883315617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 67: u = 3235 + 67*16384 = 1100963, B = 634154770, arrivals 188/207. -/
theorem cell13_arrivals :
    iter 188 634154770 = 1 ∧ iter 207 5707392929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634154770 ↔ P 5707392929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 634154770 ≠ iter k 5707392929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 67: u = 11427 + 67*32768 = 2206883, B = 1271164690, arrivals 124/132. -/
theorem cell14_arrivals :
    iter 124 1271164690 = 1 ∧ iter 132 11440482209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1271164690 ↔ P 11440482209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 131, value 2. -/
theorem cell14_meet : iter 131 1271164690 = iter 131 11440482209 := by
  decide +kernel
/-- Cell 16 at j = 67: u = 27811 + 67*131072 = 8809635, B = 5074349842, arrivals 153/107. -/
theorem cell16_arrivals :
    iter 153 5074349842 = 1 ∧ iter 107 45669148577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5074349842 ↔ P 45669148577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 152, value 2. -/
theorem cell16_meet : iter 152 5074349842 = iter 152 45669148577 := by
  decide +kernel
/-- Cell 17 at j = 67: u = 224419 + 67*262144 = 17788067, B = 10245926674, arrivals 89/165. -/
theorem cell17_arrivals :
    iter 89 10245926674 = 1 ∧ iter 165 92213340065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10245926674 ↔ P 92213340065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 10245926674 = iter 164 92213340065 := by
  decide +kernel
/-- Cell 18 at j = 67: u = 93347 + 67*524288 = 35220643, B = 20287090450, arrivals 166/212. -/
theorem cell18_arrivals :
    iter 166 20287090450 = 1 ∧ iter 212 182583814049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20287090450 ↔ P 182583814049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 20287090450 = iter 211 182583814049 := by
  decide +kernel
/-- Cell 28 at j = 67: u = 409824419 + 67*452984832 = 30759808163, B = 17717649501970, arrivals 236/225. -/
theorem cell28_arrivals :
    iter 236 17717649501970 = 1 ∧ iter 225 159458845517729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17717649501970 ↔ P 159458845517729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 17717649501970 ≠ iter k 159458845517729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 67: [0, 3, 5, 9, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 77266 ≠ iter k 695393 ∧
    iter k 623890 ≠ iter k 5615009 ∧
    iter k 2471698 ≠ iter k 22245281 ∧
    iter k 39907090 ≠ iter k 359163809 ∧
    iter k 158756626 ≠ iter k 1428809633 ∧
    iter k 320368402 ≠ iter k 2883315617 ∧
    iter k 634154770 ≠ iter k 5707392929 ∧
    iter k 17717649501970 ≠ iter k 159458845517729 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ67
