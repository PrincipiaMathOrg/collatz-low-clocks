set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3013.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3013, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3013 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3013.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3013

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










/-- Cell 0 at j = 3013: u = 0 + 3013*2 = 6026, B = 3471058, arrivals 52/90. -/
theorem cell0_arrivals :
    iter 52 3471058 = 1 ∧ iter 90 31239521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3471058 ↔ P 31239521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 3471058 = iter 89 31239521 := by
  decide +kernel
/-- Cell 1 at j = 3013: u = 1 + 3013*4 = 12053, B = 6942610, arrivals 118/107. -/
theorem cell1_arrivals :
    iter 118 6942610 = 1 ∧ iter 107 62483489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6942610 ↔ P 62483489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6942610 ≠ iter k 62483489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3013: u = 7 + 3013*8 = 24111, B = 13888018, arrivals 165/122. -/
theorem cell2_arrivals :
    iter 165 13888018 = 1 ∧ iter 122 124992161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13888018 ↔ P 124992161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13888018 ≠ iter k 124992161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3013: u = 11 + 3013*16 = 48219, B = 27774226, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 27774226 = 1 ∧ iter 139 249968033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27774226 ↔ P 249968033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 25366466. -/
theorem cell3_meet : iter 35 27774226 = iter 35 249968033 := by
  decide +kernel
/-- Cell 4 at j = 3013: u = 19 + 3013*32 = 96435, B = 55546642, arrivals 121/148. -/
theorem cell4_arrivals :
    iter 121 55546642 = 1 ∧ iter 148 499919777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55546642 ↔ P 499919777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55546642 ≠ iter k 499919777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3013: u = 3 + 3013*64 = 192835, B = 111073042, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 111073042 = 1 ∧ iter 157 999657377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111073042 ↔ P 999657377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 6679442. -/
theorem cell5_meet : iter 31 111073042 = iter 31 999657377 := by
  decide +kernel
/-- Cell 6 at j = 3013: u = 99 + 3013*128 = 385763, B = 222199570, arrivals 169/139. -/
theorem cell6_arrivals :
    iter 169 222199570 = 1 ∧ iter 139 1999796129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222199570 ↔ P 1999796129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 222199570 = iter 168 1999796129 := by
  decide +kernel
/-- Cell 7 at j = 3013: u = 35 + 3013*256 = 771363, B = 444305170, arrivals 159/75. -/
theorem cell7_arrivals :
    iter 159 444305170 = 1 ∧ iter 75 3998746529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444305170 ↔ P 3998746529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 444305170 = iter 158 3998746529 := by
  decide +kernel
/-- Cell 8 at j = 3013: u = 419 + 3013*512 = 1543075, B = 888811282, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 888811282 = 1 ∧ iter 98 7999301537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888811282 ↔ P 7999301537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 594551. -/
theorem cell8_meet : iter 47 888811282 = iter 47 7999301537 := by
  decide +kernel
/-- Cell 9 at j = 3013: u = 675 + 3013*1024 = 3085987, B = 1777528594, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1777528594 = 1 ∧ iter 115 15997757345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1777528594 ↔ P 15997757345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 78, value 71504. -/
theorem cell9_meet : iter 78 1777528594 = iter 78 15997757345 := by
  decide +kernel
/-- Cell 10 at j = 3013: u = 163 + 3013*2048 = 6170787, B = 3554373394, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 3554373394 = 1 ∧ iter 154 31989360545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3554373394 ↔ P 31989360545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 7256. -/
theorem cell10_meet : iter 114 3554373394 = iter 114 31989360545 := by
  decide +kernel
/-- Cell 11 at j = 3013: u = 1187 + 3013*4096 = 12342435, B = 7109242642, arrivals 147/117. -/
theorem cell11_arrivals :
    iter 147 7109242642 = 1 ∧ iter 117 63983183777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7109242642 ↔ P 63983183777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 7109242642 = iter 146 63983183777 := by
  decide +kernel
/-- Cell 12 at j = 3013: u = 7331 + 3013*8192 = 24689827, B = 14221340434, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 14221340434 = 1 ∧ iter 164 127992063905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14221340434 ↔ P 127992063905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 173. -/
theorem cell12_meet : iter 142 14221340434 = iter 142 127992063905 := by
  decide +kernel
/-- Cell 13 at j = 3013: u = 3235 + 3013*16384 = 49368227, B = 28436098834, arrivals 176/103. -/
theorem cell13_arrivals :
    iter 176 28436098834 = 1 ∧ iter 103 255924889505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28436098834 ↔ P 255924889505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28436098834 ≠ iter k 255924889505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3013: u = 11427 + 3013*32768 = 98741411, B = 56875052818, arrivals 204/166. -/
theorem cell14_arrivals :
    iter 204 56875052818 = 1 ∧ iter 166 511875475361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56875052818 ↔ P 511875475361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 56875052818 = iter 203 511875475361 := by
  decide +kernel
/-- Cell 16 at j = 3013: u = 27811 + 3013*131072 = 394947747, B = 227489902354, arrivals 263/168. -/
theorem cell16_arrivals :
    iter 263 227489902354 = 1 ∧ iter 168 2047409121185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227489902354 ↔ P 2047409121185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 227489902354 ≠ iter k 2047409121185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3013: u = 224419 + 3013*262144 = 790064291, B = 455077031698, arrivals 180/264. -/
theorem cell17_arrivals :
    iter 180 455077031698 = 1 ∧ iter 264 4095693285281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455077031698 ↔ P 4095693285281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 455077031698 = iter 263 4095693285281 := by
  decide +kernel
/-- Cell 18 at j = 3013: u = 93347 + 3013*524288 = 1579773091, B = 909949300498, arrivals 138/170. -/
theorem cell18_arrivals :
    iter 138 909949300498 = 1 ∧ iter 170 8189543704481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909949300498 ↔ P 8189543704481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 909949300498 = iter 169 8189543704481 := by
  decide +kernel
/-- Cell 28 at j = 3013: u = 409824419 + 3013*452984832 = 1365253123235, B = 786385798983442, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 786385798983442 = 1 ∧ iter 159 7077472190850977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786385798983442 ↔ P 7077472190850977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 114545. -/
theorem cell28_meet : iter 104 786385798983442 = iter 104 7077472190850977 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3013: [1, 2, 4, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6942610 ≠ iter k 62483489 ∧
    iter k 13888018 ≠ iter k 124992161 ∧
    iter k 55546642 ≠ iter k 499919777 ∧
    iter k 28436098834 ≠ iter k 255924889505 ∧
    iter k 227489902354 ≠ iter k 2047409121185 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3013
