set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1369.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1369, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1369 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1369.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1369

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










/-- Cell 0 at j = 1369: u = 0 + 1369*2 = 2738, B = 1577170, arrivals 108/70. -/
theorem cell0_arrivals :
    iter 108 1577170 = 1 ∧ iter 70 14194529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1577170 ↔ P 14194529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 1577170 = iter 107 14194529 := by
  decide +kernel
/-- Cell 1 at j = 1369: u = 1 + 1369*4 = 5477, B = 3154834, arrivals 155/147. -/
theorem cell1_arrivals :
    iter 155 3154834 = 1 ∧ iter 147 28393505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3154834 ↔ P 28393505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3154834 = iter 154 28393505 := by
  decide +kernel
/-- Cell 2 at j = 1369: u = 7 + 1369*8 = 10959, B = 6312466, arrivals 129/86. -/
theorem cell2_arrivals :
    iter 129 6312466 = 1 ∧ iter 86 56812193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6312466 ↔ P 56812193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6312466 ≠ iter k 56812193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1369: u = 11 + 1369*16 = 21915, B = 12623122, arrivals 103/73. -/
theorem cell3_arrivals :
    iter 103 12623122 = 1 ∧ iter 73 113608097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12623122 ↔ P 113608097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 12623122 = iter 102 113608097 := by
  decide +kernel
/-- Cell 4 at j = 1369: u = 19 + 1369*32 = 43827, B = 25244434, arrivals 93/131. -/
theorem cell4_arrivals :
    iter 93 25244434 = 1 ∧ iter 131 227199905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25244434 ↔ P 227199905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 25244434 = iter 130 227199905 := by
  decide +kernel
/-- Cell 5 at j = 1369: u = 3 + 1369*64 = 87619, B = 50468626, arrivals 189/89. -/
theorem cell5_arrivals :
    iter 189 50468626 = 1 ∧ iter 89 454217633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50468626 ↔ P 454217633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 50468626 = iter 188 454217633 := by
  decide +kernel
/-- Cell 6 at j = 1369: u = 99 + 1369*128 = 175331, B = 100990738, arrivals 141/90. -/
theorem cell6_arrivals :
    iter 141 100990738 = 1 ∧ iter 90 908916641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100990738 ↔ P 908916641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 100990738 ≠ iter k 908916641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1369: u = 35 + 1369*256 = 350499, B = 201887506, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 201887506 = 1 ∧ iter 123 1816987553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201887506 ↔ P 1816987553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 30317321. -/
theorem cell7_meet : iter 17 201887506 = iter 17 1816987553 := by
  decide +kernel
/-- Cell 8 at j = 1369: u = 419 + 1369*512 = 701347, B = 403975954, arrivals 127/173. -/
theorem cell8_arrivals :
    iter 127 403975954 = 1 ∧ iter 173 3635783585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403975954 ↔ P 3635783585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 403975954 = iter 172 3635783585 := by
  decide +kernel
/-- Cell 9 at j = 1369: u = 675 + 1369*1024 = 1402531, B = 807857938, arrivals 125/93. -/
theorem cell9_arrivals :
    iter 125 807857938 = 1 ∧ iter 93 7270721441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807857938 ↔ P 7270721441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 807857938 = iter 124 7270721441 := by
  decide +kernel
/-- Cell 10 at j = 1369: u = 163 + 1369*2048 = 2803875, B = 1615032082, arrivals 156/183. -/
theorem cell10_arrivals :
    iter 156 1615032082 = 1 ∧ iter 183 14535288737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1615032082 ↔ P 14535288737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1615032082 ≠ iter k 14535288737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1369: u = 1187 + 1369*4096 = 5608611, B = 3230560018, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3230560018 = 1 ∧ iter 127 29075040161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3230560018 ↔ P 29075040161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 344. -/
theorem cell11_meet : iter 104 3230560018 = iter 104 29075040161 := by
  decide +kernel
/-- Cell 12 at j = 1369: u = 7331 + 1369*8192 = 11222179, B = 6463975186, arrivals 180/177. -/
theorem cell12_arrivals :
    iter 180 6463975186 = 1 ∧ iter 177 58175776673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6463975186 ↔ P 58175776673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6463975186 ≠ iter k 58175776673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1369: u = 3235 + 1369*16384 = 22432931, B = 12921368338, arrivals 113/216. -/
theorem cell13_arrivals :
    iter 113 12921368338 = 1 ∧ iter 216 116292315041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12921368338 ↔ P 116292315041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12921368338 ≠ iter k 116292315041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1369: u = 11427 + 1369*32768 = 44870819, B = 25845591826, arrivals 130/198. -/
theorem cell14_arrivals :
    iter 130 25845591826 = 1 ∧ iter 198 232610326433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25845591826 ↔ P 232610326433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 25845591826 = iter 197 232610326433 := by
  decide +kernel
/-- Cell 16 at j = 1369: u = 27811 + 1369*131072 = 179465379, B = 103372058386, arrivals 170/132. -/
theorem cell16_arrivals :
    iter 170 103372058386 = 1 ∧ iter 132 930348525473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103372058386 ↔ P 930348525473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 103372058386 = iter 169 930348525473 := by
  decide +kernel
/-- Cell 17 at j = 1369: u = 224419 + 1369*262144 = 359099555, B = 206841343762, arrivals 133/185. -/
theorem cell17_arrivals :
    iter 133 206841343762 = 1 ∧ iter 185 1861572093857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206841343762 ↔ P 1861572093857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 206841343762 = iter 184 1861572093857 := by
  decide +kernel
/-- Cell 18 at j = 1369: u = 93347 + 1369*524288 = 717843619, B = 413477924626, arrivals 126/191. -/
theorem cell18_arrivals :
    iter 126 413477924626 = 1 ∧ iter 191 3721301321633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413477924626 ↔ P 3721301321633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 413477924626 ≠ iter k 3721301321633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1369: u = 409824419 + 1369*452984832 = 620546059427, B = 357434530230034, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 357434530230034 = 1 ∧ iter 177 3216910772070305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357434530230034 ↔ P 3216910772070305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 74633787632. -/
theorem cell28_meet : iter 36 357434530230034 = iter 36 3216910772070305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1369: [2, 6, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6312466 ≠ iter k 56812193 ∧
    iter k 100990738 ≠ iter k 908916641 ∧
    iter k 1615032082 ≠ iter k 14535288737 ∧
    iter k 6463975186 ≠ iter k 58175776673 ∧
    iter k 12921368338 ≠ iter k 116292315041 ∧
    iter k 413477924626 ≠ iter k 3721301321633 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1369
