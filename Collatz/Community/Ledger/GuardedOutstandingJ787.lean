set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 787.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 787, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 787 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 787.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ787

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










/-- Cell 0 at j = 787: u = 0 + 787*2 = 1574, B = 906706, arrivals 123/150. -/
theorem cell0_arrivals :
    iter 123 906706 = 1 ∧ iter 150 8160353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906706 ↔ P 8160353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 906706 ≠ iter k 8160353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 787: u = 1 + 787*4 = 3149, B = 1813906, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 1813906 = 1 ∧ iter 124 16325153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1813906 ↔ P 16325153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 1460. -/
theorem cell1_meet : iter 61 1813906 = iter 61 16325153 := by
  decide +kernel
/-- Cell 2 at j = 787: u = 7 + 787*8 = 6303, B = 3630610, arrivals 152/236. -/
theorem cell2_arrivals :
    iter 152 3630610 = 1 ∧ iter 236 32675489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3630610 ↔ P 32675489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 235, value 2. -/
theorem cell2_meet : iter 235 3630610 = iter 235 32675489 := by
  decide +kernel
/-- Cell 3 at j = 787: u = 11 + 787*16 = 12603, B = 7259410, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 7259410 = 1 ∧ iter 126 65334689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7259410 ↔ P 65334689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 5893418. -/
theorem cell3_meet : iter 32 7259410 = iter 32 65334689 := by
  decide +kernel
/-- Cell 4 at j = 787: u = 19 + 787*32 = 25203, B = 14517010, arrivals 135/192. -/
theorem cell4_arrivals :
    iter 135 14517010 = 1 ∧ iter 192 130653089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14517010 ↔ P 130653089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14517010 ≠ iter k 130653089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 787: u = 3 + 787*64 = 50371, B = 29013778, arrivals 136/163. -/
theorem cell5_arrivals :
    iter 136 29013778 = 1 ∧ iter 163 261124001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29013778 ↔ P 261124001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29013778 ≠ iter k 261124001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 787: u = 99 + 787*128 = 100835, B = 58081042, arrivals 156/91. -/
theorem cell6_arrivals :
    iter 156 58081042 = 1 ∧ iter 91 522729377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58081042 ↔ P 522729377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 58081042 ≠ iter k 522729377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 787: u = 35 + 787*256 = 201507, B = 116068114, arrivals 233/233. -/
theorem cell7_arrivals :
    iter 233 116068114 = 1 ∧ iter 233 1044613025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116068114 ↔ P 1044613025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 39217223. -/
theorem cell7_meet : iter 19 116068114 = iter 19 1044613025 := by
  decide +kernel
/-- Cell 8 at j = 787: u = 419 + 787*512 = 403363, B = 232337170, arrivals 131/139. -/
theorem cell8_arrivals :
    iter 131 232337170 = 1 ∧ iter 139 2091034529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232337170 ↔ P 2091034529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 138, value 2. -/
theorem cell8_meet : iter 138 232337170 = iter 138 2091034529 := by
  decide +kernel
/-- Cell 9 at j = 787: u = 675 + 787*1024 = 806563, B = 464580370, arrivals 59/224. -/
theorem cell9_arrivals :
    iter 59 464580370 = 1 ∧ iter 224 4181223329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464580370 ↔ P 4181223329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 464580370 ≠ iter k 4181223329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 787: u = 163 + 787*2048 = 1611939, B = 928476946, arrivals 141/141. -/
theorem cell10_arrivals :
    iter 141 928476946 = 1 ∧ iter 141 8356292513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928476946 ↔ P 8356292513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 38. -/
theorem cell10_meet : iter 126 928476946 = iter 126 8356292513 := by
  decide +kernel
/-- Cell 11 at j = 787: u = 1187 + 787*4096 = 3224739, B = 1857449746, arrivals 221/221. -/
theorem cell11_arrivals :
    iter 221 1857449746 = 1 ∧ iter 221 16717047713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1857449746 ↔ P 16717047713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 81, value 6808718. -/
theorem cell11_meet : iter 81 1857449746 = iter 81 16717047713 := by
  decide +kernel
/-- Cell 12 at j = 787: u = 7331 + 787*8192 = 6454435, B = 3717754642, arrivals 97/238. -/
theorem cell12_arrivals :
    iter 97 3717754642 = 1 ∧ iter 238 33459791777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3717754642 ↔ P 33459791777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3717754642 ≠ iter k 33459791777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 787: u = 3235 + 787*16384 = 12897443, B = 7428927250, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 7428927250 = 1 ∧ iter 171 66860345249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7428927250 ↔ P 66860345249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 95520485. -/
theorem cell13_meet : iter 57 7428927250 = iter 57 66860345249 := by
  decide +kernel
/-- Cell 14 at j = 787: u = 11427 + 787*32768 = 25799843, B = 14860709650, arrivals 107/107. -/
theorem cell14_arrivals :
    iter 107 14860709650 = 1 ∧ iter 107 133746386849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14860709650 ↔ P 133746386849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 1397918. -/
theorem cell14_meet : iter 53 14860709650 = iter 53 133746386849 := by
  decide +kernel
/-- Cell 16 at j = 787: u = 27811 + 787*131072 = 103181475, B = 59432529682, arrivals 93/174. -/
theorem cell16_arrivals :
    iter 93 59432529682 = 1 ∧ iter 174 534892767137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59432529682 ↔ P 534892767137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 59432529682 ≠ iter k 534892767137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 787: u = 224419 + 787*262144 = 206531747, B = 118962286354, arrivals 113/213. -/
theorem cell17_arrivals :
    iter 113 118962286354 = 1 ∧ iter 213 1070660577185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118962286354 ↔ P 1070660577185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 118962286354 = iter 212 1070660577185 := by
  decide +kernel
/-- Cell 18 at j = 787: u = 93347 + 787*524288 = 412708003, B = 237719809810, arrivals 206/103. -/
theorem cell18_arrivals :
    iter 206 237719809810 = 1 ∧ iter 103 2139478288289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237719809810 ↔ P 2139478288289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 237719809810 ≠ iter k 2139478288289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 787: u = 409824419 + 787*452984832 = 356908887203, B = 205579519029010, arrivals 257/295. -/
theorem cell28_arrivals :
    iter 257 205579519029010 = 1 ∧ iter 295 1850215671261089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205579519029010 ↔ P 1850215671261089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 205579519029010 = iter 294 1850215671261089 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 787: [0, 4, 5, 6, 9, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 906706 ≠ iter k 8160353 ∧
    iter k 14517010 ≠ iter k 130653089 ∧
    iter k 29013778 ≠ iter k 261124001 ∧
    iter k 58081042 ≠ iter k 522729377 ∧
    iter k 464580370 ≠ iter k 4181223329 ∧
    iter k 3717754642 ≠ iter k 33459791777 ∧
    iter k 59432529682 ≠ iter k 534892767137 ∧
    iter k 237719809810 ≠ iter k 2139478288289 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ787
