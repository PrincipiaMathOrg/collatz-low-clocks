set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1020.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1020, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1020 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1020.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1020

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










/-- Cell 0 at j = 1020: u = 0 + 1020*2 = 2040, B = 1175122, arrivals 133/144. -/
theorem cell0_arrivals :
    iter 133 1175122 = 1 ∧ iter 144 10576097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175122 ↔ P 10576097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1175122 ≠ iter k 10576097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1020: u = 1 + 1020*4 = 4081, B = 2350738, arrivals 191/145. -/
theorem cell1_arrivals :
    iter 191 2350738 = 1 ∧ iter 145 21156641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2350738 ↔ P 21156641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 2350738 = iter 190 21156641 := by
  decide +kernel
/-- Cell 2 at j = 1020: u = 7 + 1020*8 = 8167, B = 4704274, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 4704274 = 1 ∧ iter 89 42338465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4704274 ↔ P 42338465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 38. -/
theorem cell2_meet : iter 74 4704274 = iter 74 42338465 := by
  decide +kernel
/-- Cell 3 at j = 1020: u = 11 + 1020*16 = 16331, B = 9406738, arrivals 193/174. -/
theorem cell3_arrivals :
    iter 193 9406738 = 1 ∧ iter 174 84660641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9406738 ↔ P 84660641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9406738 ≠ iter k 84660641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1020: u = 19 + 1020*32 = 32659, B = 18811666, arrivals 137/140. -/
theorem cell4_arrivals :
    iter 137 18811666 = 1 ∧ iter 140 169304993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18811666 ↔ P 169304993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18811666 ≠ iter k 169304993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1020: u = 3 + 1020*64 = 65283, B = 37603090, arrivals 149/76. -/
theorem cell5_arrivals :
    iter 149 37603090 = 1 ∧ iter 76 338427809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37603090 ↔ P 338427809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37603090 ≠ iter k 338427809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1020: u = 99 + 1020*128 = 130659, B = 75259666, arrivals 177/104. -/
theorem cell6_arrivals :
    iter 177 75259666 = 1 ∧ iter 104 677336993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75259666 ↔ P 677336993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 75259666 ≠ iter k 677336993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1020: u = 35 + 1020*256 = 261155, B = 150425362, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 150425362 = 1 ∧ iter 132 1353828257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150425362 ↔ P 1353828257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15059522. -/
theorem cell7_meet : iter 16 150425362 = iter 16 1353828257 := by
  decide +kernel
/-- Cell 8 at j = 1020: u = 419 + 1020*512 = 522659, B = 301051666, arrivals 125/152. -/
theorem cell8_arrivals :
    iter 125 301051666 = 1 ∧ iter 152 2709464993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301051666 ↔ P 2709464993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 301051666 ≠ iter k 2709464993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1020: u = 675 + 1020*1024 = 1045155, B = 602009362, arrivals 96/145. -/
theorem cell9_arrivals :
    iter 96 602009362 = 1 ∧ iter 145 5418084257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602009362 ↔ P 5418084257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 602009362 ≠ iter k 5418084257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1020: u = 163 + 1020*2048 = 2089123, B = 1203334930, arrivals 97/238. -/
theorem cell10_arrivals :
    iter 97 1203334930 = 1 ∧ iter 238 10830014369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203334930 ↔ P 10830014369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1203334930 ≠ iter k 10830014369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1020: u = 1187 + 1020*4096 = 4179107, B = 2407165714, arrivals 201/201. -/
theorem cell11_arrivals :
    iter 201 2407165714 = 1 ∧ iter 201 21664491425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2407165714 ↔ P 21664491425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 64336133. -/
theorem cell11_meet : iter 29 2407165714 = iter 29 21664491425 := by
  decide +kernel
/-- Cell 12 at j = 1020: u = 7331 + 1020*8192 = 8363171, B = 4817186578, arrivals 99/183. -/
theorem cell12_arrivals :
    iter 99 4817186578 = 1 ∧ iter 183 43354679201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4817186578 ↔ P 43354679201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 4817186578 = iter 182 43354679201 := by
  decide +kernel
/-- Cell 13 at j = 1020: u = 3235 + 1020*16384 = 16714915, B = 9627791122, arrivals 130/187. -/
theorem cell13_arrivals :
    iter 130 9627791122 = 1 ∧ iter 187 86650120097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9627791122 ↔ P 86650120097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9627791122 ≠ iter k 86650120097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1020: u = 11427 + 1020*32768 = 33434787, B = 19258437394, arrivals 250/204. -/
theorem cell14_arrivals :
    iter 250 19258437394 = 1 ∧ iter 204 173325936545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19258437394 ↔ P 173325936545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 19258437394 = iter 249 173325936545 := by
  decide +kernel
/-- Cell 16 at j = 1020: u = 27811 + 1020*131072 = 133721251, B = 77023440658, arrivals 206/103. -/
theorem cell16_arrivals :
    iter 206 77023440658 = 1 ∧ iter 103 693210965921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77023440658 ↔ P 693210965921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 77023440658 ≠ iter k 693210965921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1020: u = 224419 + 1020*262144 = 267611299, B = 154144108306, arrivals 104/131. -/
theorem cell17_arrivals :
    iter 104 154144108306 = 1 ∧ iter 131 1387296974753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154144108306 ↔ P 1387296974753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 154144108306 ≠ iter k 1387296974753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1020: u = 93347 + 1020*524288 = 534867107, B = 308083453714, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 308083453714 = 1 ∧ iter 208 2772751083425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308083453714 ↔ P 2772751083425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 191036. -/
theorem cell18_meet : iter 65 308083453714 = iter 65 2772751083425 := by
  decide +kernel
/-- Cell 28 at j = 1020: u = 409824419 + 1020*452984832 = 462454353059, B = 266373707362066, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 266373707362066 = 1 ∧ iter 194 2397363366258593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266373707362066 ↔ P 2397363366258593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 140787913502. -/
theorem cell28_meet : iter 41 266373707362066 = iter 41 2397363366258593 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1020: [0, 3, 4, 5, 6, 8, 9, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1175122 ≠ iter k 10576097 ∧
    iter k 9406738 ≠ iter k 84660641 ∧
    iter k 18811666 ≠ iter k 169304993 ∧
    iter k 37603090 ≠ iter k 338427809 ∧
    iter k 75259666 ≠ iter k 677336993 ∧
    iter k 301051666 ≠ iter k 2709464993 ∧
    iter k 602009362 ≠ iter k 5418084257 ∧
    iter k 1203334930 ≠ iter k 10830014369 ∧
    iter k 9627791122 ≠ iter k 86650120097 ∧
    iter k 77023440658 ≠ iter k 693210965921 ∧
    iter k 154144108306 ≠ iter k 1387296974753 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1020
