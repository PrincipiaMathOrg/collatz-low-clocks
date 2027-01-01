set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2491.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2491, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2491 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2491.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2491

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










/-- Cell 0 at j = 2491: u = 0 + 2491*2 = 4982, B = 2869714, arrivals 82/85. -/
theorem cell0_arrivals :
    iter 82 2869714 = 1 ∧ iter 85 25827425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2869714 ↔ P 25827425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2869714 ≠ iter k 25827425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2491: u = 1 + 2491*4 = 9965, B = 5739922, arrivals 56/83. -/
theorem cell1_arrivals :
    iter 56 5739922 = 1 ∧ iter 83 51659297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5739922 ↔ P 51659297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5739922 ≠ iter k 51659297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2491: u = 7 + 2491*8 = 19935, B = 11482642, arrivals 160/206. -/
theorem cell2_arrivals :
    iter 160 11482642 = 1 ∧ iter 206 103343777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11482642 ↔ P 103343777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 205, value 2. -/
theorem cell2_meet : iter 205 11482642 = iter 205 103343777 := by
  decide +kernel
/-- Cell 3 at j = 2491: u = 11 + 2491*16 = 39867, B = 22963474, arrivals 161/264. -/
theorem cell3_arrivals :
    iter 161 22963474 = 1 ∧ iter 264 206671265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22963474 ↔ P 206671265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22963474 ≠ iter k 206671265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2491: u = 19 + 2491*32 = 79731, B = 45925138, arrivals 86/208. -/
theorem cell4_arrivals :
    iter 86 45925138 = 1 ∧ iter 208 413326241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45925138 ↔ P 413326241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 45925138 = iter 207 413326241 := by
  decide +kernel
/-- Cell 5 at j = 2491: u = 3 + 2491*64 = 159427, B = 91830034, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 91830034 = 1 ∧ iter 125 826470305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91830034 ↔ P 826470305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 174926. -/
theorem cell5_meet : iter 55 91830034 = iter 55 826470305 := by
  decide +kernel
/-- Cell 6 at j = 2491: u = 99 + 2491*128 = 318947, B = 183713554, arrivals 164/202. -/
theorem cell6_arrivals :
    iter 164 183713554 = 1 ∧ iter 202 1653421985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183713554 ↔ P 1653421985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 183713554 = iter 201 1653421985 := by
  decide +kernel
/-- Cell 7 at j = 2491: u = 35 + 2491*256 = 637731, B = 367333138, arrivals 146/127. -/
theorem cell7_arrivals :
    iter 146 367333138 = 1 ∧ iter 127 3305998241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367333138 ↔ P 3305998241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 367333138 ≠ iter k 3305998241 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2491: u = 419 + 2491*512 = 1275811, B = 734867218, arrivals 147/204. -/
theorem cell8_arrivals :
    iter 147 734867218 = 1 ∧ iter 204 6613804961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734867218 ↔ P 6613804961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 734867218 ≠ iter k 6613804961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2491: u = 675 + 2491*1024 = 2551459, B = 1469640466, arrivals 167/205. -/
theorem cell9_arrivals :
    iter 167 1469640466 = 1 ∧ iter 205 13226764193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1469640466 ↔ P 13226764193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 1469640466 = iter 204 13226764193 := by
  decide +kernel
/-- Cell 10 at j = 2491: u = 163 + 2491*2048 = 5101731, B = 2938597138, arrivals 168/130. -/
theorem cell10_arrivals :
    iter 168 2938597138 = 1 ∧ iter 130 26447374241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2938597138 ↔ P 26447374241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2938597138 = iter 167 26447374241 := by
  decide +kernel
/-- Cell 11 at j = 2491: u = 1187 + 2491*4096 = 10204323, B = 5877690130, arrivals 161/207. -/
theorem cell11_arrivals :
    iter 161 5877690130 = 1 ∧ iter 207 52899211169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5877690130 ↔ P 52899211169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5877690130 = iter 206 52899211169 := by
  decide +kernel
/-- Cell 12 at j = 2491: u = 7331 + 2491*8192 = 20413603, B = 11758235410, arrivals 216/208. -/
theorem cell12_arrivals :
    iter 216 11758235410 = 1 ∧ iter 208 105824118689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11758235410 ↔ P 105824118689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 11758235410 = iter 215 105824118689 := by
  decide +kernel
/-- Cell 13 at j = 2491: u = 3235 + 2491*16384 = 40815779, B = 23509888786, arrivals 163/190. -/
theorem cell13_arrivals :
    iter 163 23509888786 = 1 ∧ iter 190 211588999073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23509888786 ↔ P 211588999073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23509888786 ≠ iter k 211588999073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2491: u = 11427 + 2491*32768 = 81636515, B = 47022632722, arrivals 134/107. -/
theorem cell14_arrivals :
    iter 134 47022632722 = 1 ∧ iter 107 423203694497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47022632722 ↔ P 423203694497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47022632722 ≠ iter k 423203694497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2491: u = 27811 + 2491*131072 = 326528163, B = 188080221970, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 188080221970 = 1 ∧ iter 155 1692721997729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188080221970 ↔ P 1692721997729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 372355958. -/
theorem cell16_meet : iter 28 188080221970 = iter 28 1692721997729 := by
  decide +kernel
/-- Cell 17 at j = 2491: u = 224419 + 2491*262144 = 653225123, B = 376257670930, arrivals 221/221. -/
theorem cell17_arrivals :
    iter 221 376257670930 = 1 ∧ iter 221 3386319038369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376257670930 ↔ P 3386319038369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 212362688. -/
theorem cell17_meet : iter 52 376257670930 = iter 52 3386319038369 := by
  decide +kernel
/-- Cell 18 at j = 2491: u = 93347 + 2491*524288 = 1306094755, B = 752310578962, arrivals 138/260. -/
theorem cell18_arrivals :
    iter 138 752310578962 = 1 ∧ iter 260 6770795210657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752310578962 ↔ P 6770795210657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 259, value 2. -/
theorem cell18_meet : iter 259 752310578962 = iter 259 6770795210657 := by
  decide +kernel
/-- Cell 28 at j = 2491: u = 409824419 + 2491*452984832 = 1128795040931, B = 650185943576338, arrivals 246/189. -/
theorem cell28_arrivals :
    iter 246 650185943576338 = 1 ∧ iter 189 5851673492187041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650185943576338 ↔ P 5851673492187041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 650185943576338 ≠ iter k 5851673492187041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2491: [0, 1, 3, 7, 8, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2869714 ≠ iter k 25827425 ∧
    iter k 5739922 ≠ iter k 51659297 ∧
    iter k 22963474 ≠ iter k 206671265 ∧
    iter k 367333138 ≠ iter k 3305998241 ∧
    iter k 734867218 ≠ iter k 6613804961 ∧
    iter k 23509888786 ≠ iter k 211588999073 ∧
    iter k 47022632722 ≠ iter k 423203694497 ∧
    iter k 650185943576338 ≠ iter k 5851673492187041 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2491
