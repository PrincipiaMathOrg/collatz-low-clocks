set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2304.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2304, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2304 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2304.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2304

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










/-- Cell 0 at j = 2304: u = 0 + 2304*2 = 4608, B = 2654290, arrivals 104/115. -/
theorem cell0_arrivals :
    iter 104 2654290 = 1 ∧ iter 115 23888609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2654290 ↔ P 23888609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2654290 ≠ iter k 23888609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2304: u = 1 + 2304*4 = 9217, B = 5309074, arrivals 67/143. -/
theorem cell1_arrivals :
    iter 67 5309074 = 1 ∧ iter 143 47781665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5309074 ↔ P 47781665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5309074 = iter 142 47781665 := by
  decide +kernel
/-- Cell 2 at j = 2304: u = 7 + 2304*8 = 18439, B = 10620946, arrivals 190/87. -/
theorem cell2_arrivals :
    iter 190 10620946 = 1 ∧ iter 87 95588513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10620946 ↔ P 95588513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10620946 ≠ iter k 95588513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2304: u = 11 + 2304*16 = 36875, B = 21240082, arrivals 88/145. -/
theorem cell3_arrivals :
    iter 88 21240082 = 1 ∧ iter 145 191160737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21240082 ↔ P 191160737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21240082 ≠ iter k 191160737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2304: u = 19 + 2304*32 = 73747, B = 42478354, arrivals 89/70. -/
theorem cell4_arrivals :
    iter 89 42478354 = 1 ∧ iter 70 382305185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42478354 ↔ P 382305185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42478354 ≠ iter k 382305185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2304: u = 3 + 2304*64 = 147459, B = 84936466, arrivals 185/109. -/
theorem cell5_arrivals :
    iter 185 84936466 = 1 ∧ iter 109 764428193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84936466 ↔ P 764428193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 184, value 2. -/
theorem cell5_meet : iter 184 84936466 = iter 184 764428193 := by
  decide +kernel
/-- Cell 6 at j = 2304: u = 99 + 2304*128 = 295011, B = 169926418, arrivals 91/148. -/
theorem cell6_arrivals :
    iter 91 169926418 = 1 ∧ iter 148 1529337761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169926418 ↔ P 1529337761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169926418 ≠ iter k 1529337761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2304: u = 35 + 2304*256 = 589859, B = 339758866, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 339758866 = 1 ∧ iter 111 3057829793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339758866 ↔ P 3057829793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34014251. -/
theorem cell7_meet : iter 16 339758866 = iter 16 3057829793 := by
  decide +kernel
/-- Cell 8 at j = 2304: u = 419 + 2304*512 = 1180067, B = 679718674, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 679718674 = 1 ∧ iter 112 6117468065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679718674 ↔ P 6117468065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 51036464. -/
theorem cell8_meet : iter 18 679718674 = iter 18 6117468065 := by
  decide +kernel
/-- Cell 9 at j = 2304: u = 675 + 2304*1024 = 2359971, B = 1359343378, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 1359343378 = 1 ∧ iter 197 12234090401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1359343378 ↔ P 12234090401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 587. -/
theorem cell9_meet : iter 121 1359343378 = iter 121 12234090401 := by
  decide +kernel
/-- Cell 10 at j = 2304: u = 163 + 2304*2048 = 4718755, B = 2718002962, arrivals 114/258. -/
theorem cell10_arrivals :
    iter 114 2718002962 = 1 ∧ iter 258 24462026657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2718002962 ↔ P 24462026657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 257, value 2. -/
theorem cell10_meet : iter 257 2718002962 = iter 257 24462026657 := by
  decide +kernel
/-- Cell 11 at j = 2304: u = 1187 + 2304*4096 = 9438371, B = 5436501778, arrivals 77/126. -/
theorem cell11_arrivals :
    iter 77 5436501778 = 1 ∧ iter 126 48928516001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5436501778 ↔ P 48928516001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5436501778 ≠ iter k 48928516001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2304: u = 7331 + 2304*8192 = 18881699, B = 10875858706, arrivals 200/127. -/
theorem cell12_arrivals :
    iter 200 10875858706 = 1 ∧ iter 127 97882728353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10875858706 ↔ P 97882728353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10875858706 ≠ iter k 97882728353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2304: u = 3235 + 2304*16384 = 37751971, B = 21745135378, arrivals 193/125. -/
theorem cell13_arrivals :
    iter 193 21745135378 = 1 ∧ iter 125 195706218401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21745135378 ↔ P 195706218401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 21745135378 = iter 192 195706218401 := by
  decide +kernel
/-- Cell 14 at j = 2304: u = 11427 + 2304*32768 = 75508899, B = 43493125906, arrivals 99/156. -/
theorem cell14_arrivals :
    iter 99 43493125906 = 1 ∧ iter 156 391438133153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43493125906 ↔ P 391438133153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43493125906 ≠ iter k 391438133153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2304: u = 27811 + 2304*131072 = 302017699, B = 173962194706, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 173962194706 = 1 ∧ iter 131 1565659752353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173962194706 ↔ P 1565659752353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 1166312. -/
theorem cell16_meet : iter 79 173962194706 = iter 79 1565659752353 := by
  decide +kernel
/-- Cell 17 at j = 2304: u = 224419 + 2304*262144 = 604204195, B = 348021616402, arrivals 159/167. -/
theorem cell17_arrivals :
    iter 159 348021616402 = 1 ∧ iter 167 3132194547617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348021616402 ↔ P 3132194547617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 348021616402 = iter 166 3132194547617 := by
  decide +kernel
/-- Cell 18 at j = 2304: u = 93347 + 2304*524288 = 1208052899, B = 695838469906, arrivals 168/179. -/
theorem cell18_arrivals :
    iter 168 695838469906 = 1 ∧ iter 179 6262546229153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695838469906 ↔ P 6262546229153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 695838469906 ≠ iter k 6262546229153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2304: u = 409824419 + 2304*452984832 = 1044086877347, B = 601394041351954, arrivals 249/219. -/
theorem cell28_arrivals :
    iter 249 601394041351954 = 1 ∧ iter 219 5412546372167585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601394041351954 ↔ P 5412546372167585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 601394041351954 = iter 248 5412546372167585 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2304: [0, 2, 3, 4, 6, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2654290 ≠ iter k 23888609 ∧
    iter k 10620946 ≠ iter k 95588513 ∧
    iter k 21240082 ≠ iter k 191160737 ∧
    iter k 42478354 ≠ iter k 382305185 ∧
    iter k 169926418 ≠ iter k 1529337761 ∧
    iter k 5436501778 ≠ iter k 48928516001 ∧
    iter k 10875858706 ≠ iter k 97882728353 ∧
    iter k 43493125906 ≠ iter k 391438133153 ∧
    iter k 695838469906 ≠ iter k 6262546229153 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2304
