set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1186.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1186, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1186 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1186.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1186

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










/-- Cell 0 at j = 1186: u = 0 + 1186*2 = 2372, B = 1366354, arrivals 149/130. -/
theorem cell0_arrivals :
    iter 149 1366354 = 1 ∧ iter 130 12297185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1366354 ↔ P 12297185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1366354 ≠ iter k 12297185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1186: u = 1 + 1186*4 = 4745, B = 2733202, arrivals 74/131. -/
theorem cell1_arrivals :
    iter 74 2733202 = 1 ∧ iter 131 24598817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2733202 ↔ P 24598817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2733202 ≠ iter k 24598817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1186: u = 7 + 1186*8 = 9495, B = 5469202, arrivals 59/132. -/
theorem cell2_arrivals :
    iter 59 5469202 = 1 ∧ iter 132 49222817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5469202 ↔ P 49222817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5469202 ≠ iter k 49222817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1186: u = 11 + 1186*16 = 18987, B = 10936594, arrivals 152/217. -/
theorem cell3_arrivals :
    iter 152 10936594 = 1 ∧ iter 217 98429345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10936594 ↔ P 98429345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10936594 ≠ iter k 98429345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1186: u = 19 + 1186*32 = 37971, B = 21871378, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 21871378 = 1 ∧ iter 129 196842401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21871378 ↔ P 196842401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 986438. -/
theorem cell4_meet : iter 33 21871378 = iter 33 196842401 := by
  decide +kernel
/-- Cell 5 at j = 1186: u = 3 + 1186*64 = 75907, B = 43722514, arrivals 81/81. -/
theorem cell5_arrivals :
    iter 81 43722514 = 1 ∧ iter 81 393502625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43722514 ↔ P 393502625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 5539880. -/
theorem cell5_meet : iter 22 43722514 = iter 22 393502625 := by
  decide +kernel
/-- Cell 6 at j = 1186: u = 99 + 1186*128 = 151907, B = 87498514, arrivals 90/220. -/
theorem cell6_arrivals :
    iter 90 87498514 = 1 ∧ iter 220 787486625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87498514 ↔ P 787486625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 219, value 2. -/
theorem cell6_meet : iter 219 87498514 = iter 219 787486625 := by
  decide +kernel
/-- Cell 7 at j = 1186: u = 35 + 1186*256 = 303651, B = 174903058, arrivals 175/64. -/
theorem cell7_arrivals :
    iter 175 174903058 = 1 ∧ iter 64 1574127521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174903058 ↔ P 1574127521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 174903058 ≠ iter k 1574127521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1186: u = 419 + 1186*512 = 607651, B = 350007058, arrivals 222/81. -/
theorem cell8_arrivals :
    iter 222 350007058 = 1 ∧ iter 81 3150063521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350007058 ↔ P 3150063521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 350007058 ≠ iter k 3150063521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1186: u = 675 + 1186*1024 = 1215139, B = 699920146, arrivals 93/223. -/
theorem cell9_arrivals :
    iter 93 699920146 = 1 ∧ iter 223 6299281313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699920146 ↔ P 6299281313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 222, value 2. -/
theorem cell9_meet : iter 222 699920146 = iter 222 6299281313 := by
  decide +kernel
/-- Cell 10 at j = 1186: u = 163 + 1186*2048 = 2429091, B = 1399156498, arrivals 159/151. -/
theorem cell10_arrivals :
    iter 159 1399156498 = 1 ∧ iter 151 12592408481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1399156498 ↔ P 12592408481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 1399156498 = iter 158 12592408481 := by
  decide +kernel
/-- Cell 11 at j = 1186: u = 1187 + 1186*4096 = 4859043, B = 2798808850, arrivals 133/179. -/
theorem cell11_arrivals :
    iter 133 2798808850 = 1 ∧ iter 179 25189279649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2798808850 ↔ P 25189279649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 2798808850 = iter 178 25189279649 := by
  decide +kernel
/-- Cell 12 at j = 1186: u = 7331 + 1186*8192 = 9723043, B = 5600472850, arrivals 153/142. -/
theorem cell12_arrivals :
    iter 153 5600472850 = 1 ∧ iter 142 50404255649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5600472850 ↔ P 50404255649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5600472850 ≠ iter k 50404255649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1186: u = 3235 + 1186*16384 = 19434659, B = 11194363666, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 11194363666 = 1 ∧ iter 181 100749272993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11194363666 ↔ P 100749272993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 1579547. -/
theorem cell13_meet : iter 54 11194363666 = iter 54 100749272993 := by
  decide +kernel
/-- Cell 14 at j = 1186: u = 11427 + 1186*32768 = 38874275, B = 22391582482, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 22391582482 = 1 ∧ iter 155 201524242337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22391582482 ↔ P 201524242337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 9985565. -/
theorem cell14_meet : iter 46 22391582482 = iter 46 201524242337 := by
  decide +kernel
/-- Cell 16 at j = 1186: u = 27811 + 1186*131072 = 155479203, B = 89556021010, arrivals 173/184. -/
theorem cell16_arrivals :
    iter 173 89556021010 = 1 ∧ iter 184 806004189089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89556021010 ↔ P 806004189089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 89556021010 ≠ iter k 806004189089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1186: u = 224419 + 1186*262144 = 311127203, B = 179209269010, arrivals 158/231. -/
theorem cell17_arrivals :
    iter 158 179209269010 = 1 ∧ iter 231 1612883421089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179209269010 ↔ P 1612883421089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 179209269010 ≠ iter k 1612883421089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1186: u = 93347 + 1186*524288 = 621898915, B = 358213775122, arrivals 186/186. -/
theorem cell18_arrivals :
    iter 186 358213775122 = 1 ∧ iter 186 3223923976097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358213775122 ↔ P 3223923976097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 2639. -/
theorem cell18_meet : iter 92 358213775122 = iter 92 3223923976097 := by
  decide +kernel
/-- Cell 28 at j = 1186: u = 409824419 + 1186*452984832 = 537649835171, B = 309686305058578, arrivals 153/218. -/
theorem cell28_arrivals :
    iter 153 309686305058578 = 1 ∧ iter 218 2787176745527201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309686305058578 ↔ P 2787176745527201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 309686305058578 ≠ iter k 2787176745527201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1186: [0, 1, 2, 3, 7, 8, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1366354 ≠ iter k 12297185 ∧
    iter k 2733202 ≠ iter k 24598817 ∧
    iter k 5469202 ≠ iter k 49222817 ∧
    iter k 10936594 ≠ iter k 98429345 ∧
    iter k 174903058 ≠ iter k 1574127521 ∧
    iter k 350007058 ≠ iter k 3150063521 ∧
    iter k 5600472850 ≠ iter k 50404255649 ∧
    iter k 89556021010 ≠ iter k 806004189089 ∧
    iter k 179209269010 ≠ iter k 1612883421089 ∧
    iter k 309686305058578 ≠ iter k 2787176745527201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1186
