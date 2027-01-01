set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4086.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4086, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4086 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4086.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4086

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










/-- Cell 0 at j = 4086: u = 0 + 4086*2 = 8172, B = 4707154, arrivals 138/119. -/
theorem cell0_arrivals :
    iter 138 4707154 = 1 ∧ iter 119 42364385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4707154 ↔ P 42364385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4707154 ≠ iter k 42364385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4086: u = 1 + 4086*4 = 16345, B = 9414802, arrivals 109/136. -/
theorem cell1_arrivals :
    iter 109 9414802 = 1 ∧ iter 136 84733217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9414802 ↔ P 84733217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9414802 ≠ iter k 84733217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4086: u = 7 + 4086*8 = 32695, B = 18832402, arrivals 72/121. -/
theorem cell2_arrivals :
    iter 72 18832402 = 1 ∧ iter 121 169491617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18832402 ↔ P 169491617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18832402 ≠ iter k 169491617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4086: u = 11 + 4086*16 = 65387, B = 37662994, arrivals 149/168. -/
theorem cell3_arrivals :
    iter 149 37662994 = 1 ∧ iter 168 338966945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37662994 ↔ P 338966945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37662994 ≠ iter k 338966945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4086: u = 19 + 4086*32 = 130771, B = 75324178, arrivals 150/131. -/
theorem cell4_arrivals :
    iter 150 75324178 = 1 ∧ iter 131 677917601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75324178 ↔ P 677917601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75324178 ≠ iter k 677917601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4086: u = 3 + 4086*64 = 261507, B = 150628114, arrivals 132/140. -/
theorem cell5_arrivals :
    iter 132 150628114 = 1 ∧ iter 140 1355653025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150628114 ↔ P 1355653025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 150628114 = iter 139 1355653025 := by
  decide +kernel
/-- Cell 6 at j = 4086: u = 99 + 4086*128 = 523107, B = 301309714, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 301309714 = 1 ∧ iter 95 2711787425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301309714 ↔ P 2711787425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 21474884. -/
theorem cell6_meet : iter 26 301309714 = iter 26 2711787425 := by
  decide +kernel
/-- Cell 7 at j = 4086: u = 35 + 4086*256 = 1046051, B = 602525458, arrivals 96/142. -/
theorem cell7_arrivals :
    iter 96 602525458 = 1 ∧ iter 142 5422729121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602525458 ↔ P 5422729121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 141, value 2. -/
theorem cell7_meet : iter 141 602525458 = iter 141 5422729121 := by
  decide +kernel
/-- Cell 8 at j = 4086: u = 419 + 4086*512 = 2092451, B = 1205251858, arrivals 181/200. -/
theorem cell8_arrivals :
    iter 181 1205251858 = 1 ∧ iter 200 10847266721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205251858 ↔ P 10847266721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1205251858 ≠ iter k 10847266721 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4086: u = 675 + 4086*1024 = 4184739, B = 2410409746, arrivals 98/201. -/
theorem cell9_arrivals :
    iter 98 2410409746 = 1 ∧ iter 201 21693687713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2410409746 ↔ P 21693687713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2410409746 ≠ iter k 21693687713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4086: u = 163 + 4086*2048 = 8368291, B = 4820135698, arrivals 202/210. -/
theorem cell10_arrivals :
    iter 202 4820135698 = 1 ∧ iter 210 43381221281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4820135698 ↔ P 43381221281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 209, value 2. -/
theorem cell10_meet : iter 209 4820135698 = iter 209 43381221281 := by
  decide +kernel
/-- Cell 11 at j = 4086: u = 1187 + 4086*4096 = 16737443, B = 9640767250, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 9640767250 = 1 ∧ iter 146 86766905249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9640767250 ↔ P 86766905249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 96625514. -/
theorem cell11_meet : iter 32 9640767250 = iter 32 86766905249 := by
  decide +kernel
/-- Cell 12 at j = 4086: u = 7331 + 4086*8192 = 33479843, B = 19284389650, arrivals 158/196. -/
theorem cell12_arrivals :
    iter 158 19284389650 = 1 ∧ iter 196 173559506849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19284389650 ↔ P 173559506849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 19284389650 = iter 195 173559506849 := by
  decide +kernel
/-- Cell 13 at j = 4086: u = 3235 + 4086*16384 = 66948259, B = 38562197266, arrivals 243/243. -/
theorem cell13_arrivals :
    iter 243 38562197266 = 1 ∧ iter 243 347059775393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38562197266 ↔ P 347059775393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 20659556. -/
theorem cell13_meet : iter 60 38562197266 = iter 60 347059775393 := by
  decide +kernel
/-- Cell 14 at j = 4086: u = 11427 + 4086*32768 = 133901475, B = 77127249682, arrivals 206/206. -/
theorem cell14_arrivals :
    iter 206 77127249682 = 1 ∧ iter 206 694145247137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77127249682 ↔ P 694145247137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 29. -/
theorem cell14_meet : iter 193 77127249682 = iter 193 694145247137 := by
  decide +kernel
/-- Cell 16 at j = 4086: u = 27811 + 4086*131072 = 535588003, B = 308498689810, arrivals 216/181. -/
theorem cell16_arrivals :
    iter 216 308498689810 = 1 ∧ iter 181 2776488208289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308498689810 ↔ P 2776488208289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308498689810 ≠ iter k 2776488208289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4086: u = 224419 + 4086*262144 = 1071344803, B = 617094606610, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 617094606610 = 1 ∧ iter 182 5553851459489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617094606610 ↔ P 5553851459489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 5114. -/
theorem cell17_meet : iter 95 617094606610 = iter 95 5553851459489 := by
  decide +kernel
/-- Cell 18 at j = 4086: u = 93347 + 4086*524288 = 2142334115, B = 1233984450322, arrivals 275/218. -/
theorem cell18_arrivals :
    iter 275 1233984450322 = 1 ∧ iter 218 11105860052897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233984450322 ↔ P 11105860052897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1233984450322 ≠ iter k 11105860052897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4086: u = 409824419 + 4086*452984832 = 1851305847971, B = 1066352168431378, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1066352168431378 = 1 ∧ iter 253 9597169515882401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066352168431378 ↔ P 9597169515882401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 2125478. -/
theorem cell28_meet : iter 124 1066352168431378 = iter 124 9597169515882401 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4086: [0, 1, 2, 3, 4, 8, 9, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4707154 ≠ iter k 42364385 ∧
    iter k 9414802 ≠ iter k 84733217 ∧
    iter k 18832402 ≠ iter k 169491617 ∧
    iter k 37662994 ≠ iter k 338966945 ∧
    iter k 75324178 ≠ iter k 677917601 ∧
    iter k 1205251858 ≠ iter k 10847266721 ∧
    iter k 2410409746 ≠ iter k 21693687713 ∧
    iter k 308498689810 ≠ iter k 2776488208289 ∧
    iter k 1233984450322 ≠ iter k 11105860052897 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4086
