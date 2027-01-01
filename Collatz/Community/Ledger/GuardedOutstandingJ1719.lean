set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1719.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1719, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1719 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1719.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1719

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










/-- Cell 0 at j = 1719: u = 0 + 1719*2 = 3438, B = 1980370, arrivals 186/83. -/
theorem cell0_arrivals :
    iter 186 1980370 = 1 ∧ iter 83 17823329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1980370 ↔ P 17823329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1980370 ≠ iter k 17823329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1719: u = 1 + 1719*4 = 6877, B = 3961234, arrivals 84/187. -/
theorem cell1_arrivals :
    iter 84 3961234 = 1 ∧ iter 187 35651105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3961234 ↔ P 35651105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3961234 ≠ iter k 35651105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1719: u = 7 + 1719*8 = 13759, B = 7925266, arrivals 131/131. -/
theorem cell2_arrivals :
    iter 131 7925266 = 1 ∧ iter 131 71327393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7925266 ↔ P 71327393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 127235. -/
theorem cell2_meet : iter 44 7925266 = iter 44 71327393 := by
  decide +kernel
/-- Cell 3 at j = 1719: u = 11 + 1719*16 = 27515, B = 15848722, arrivals 132/105. -/
theorem cell3_arrivals :
    iter 132 15848722 = 1 ∧ iter 105 142638497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15848722 ↔ P 142638497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15848722 ≠ iter k 142638497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1719: u = 19 + 1719*32 = 55027, B = 31695634, arrivals 125/125. -/
theorem cell4_arrivals :
    iter 125 31695634 = 1 ∧ iter 125 285260705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31695634 ↔ P 285260705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 20. -/
theorem cell4_meet : iter 119 31695634 = iter 119 285260705 := by
  decide +kernel
/-- Cell 5 at j = 1719: u = 3 + 1719*64 = 110019, B = 63371026, arrivals 145/115. -/
theorem cell5_arrivals :
    iter 145 63371026 = 1 ∧ iter 115 570339233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63371026 ↔ P 570339233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 63371026 = iter 144 570339233 := by
  decide +kernel
/-- Cell 6 at j = 1719: u = 99 + 1719*128 = 220131, B = 126795538, arrivals 211/192. -/
theorem cell6_arrivals :
    iter 211 126795538 = 1 ∧ iter 192 1141159841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126795538 ↔ P 1141159841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 126795538 ≠ iter k 1141159841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1719: u = 35 + 1719*256 = 440099, B = 253497106, arrivals 136/71. -/
theorem cell7_arrivals :
    iter 136 253497106 = 1 ∧ iter 71 2281473953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253497106 ↔ P 2281473953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 253497106 ≠ iter k 2281473953 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1719: u = 419 + 1719*512 = 880547, B = 507195154, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 507195154 = 1 ∧ iter 137 4564756385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507195154 ↔ P 4564756385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 24099140. -/
theorem cell8_meet : iter 25 507195154 = iter 25 4564756385 := by
  decide +kernel
/-- Cell 9 at j = 1719: u = 675 + 1719*1024 = 1760931, B = 1014296338, arrivals 130/157. -/
theorem cell9_arrivals :
    iter 130 1014296338 = 1 ∧ iter 157 9128667041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014296338 ↔ P 9128667041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1014296338 ≠ iter k 9128667041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1719: u = 163 + 1719*2048 = 3520675, B = 2027908882, arrivals 77/177. -/
theorem cell10_arrivals :
    iter 77 2027908882 = 1 ∧ iter 177 18251179937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2027908882 ↔ P 18251179937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2027908882 = iter 176 18251179937 := by
  decide +kernel
/-- Cell 11 at j = 1719: u = 1187 + 1719*4096 = 7042211, B = 4056313618, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 4056313618 = 1 ∧ iter 132 36506822561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4056313618 ↔ P 36506822561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 1532. -/
theorem cell11_meet : iter 99 4056313618 = iter 99 36506822561 := by
  decide +kernel
/-- Cell 12 at j = 1719: u = 7331 + 1719*8192 = 14089379, B = 8115482386, arrivals 141/133. -/
theorem cell12_arrivals :
    iter 141 8115482386 = 1 ∧ iter 133 73039341473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8115482386 ↔ P 73039341473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8115482386 = iter 140 73039341473 := by
  decide +kernel
/-- Cell 13 at j = 1719: u = 3235 + 1719*16384 = 28167331, B = 16224382738, arrivals 80/161. -/
theorem cell13_arrivals :
    iter 80 16224382738 = 1 ∧ iter 161 146019444641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16224382738 ↔ P 146019444641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16224382738 ≠ iter k 146019444641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1719: u = 11427 + 1719*32768 = 56339619, B = 32451620626, arrivals 200/143. -/
theorem cell14_arrivals :
    iter 200 32451620626 = 1 ∧ iter 143 292064585633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32451620626 ↔ P 292064585633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32451620626 ≠ iter k 292064585633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1719: u = 27811 + 1719*131072 = 225340579, B = 129796173586, arrivals 164/126. -/
theorem cell16_arrivals :
    iter 164 129796173586 = 1 ∧ iter 126 1168165562273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129796173586 ↔ P 1168165562273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 129796173586 = iter 163 1168165562273 := by
  decide +kernel
/-- Cell 17 at j = 1719: u = 224419 + 1719*262144 = 450849955, B = 259689574162, arrivals 100/184. -/
theorem cell17_arrivals :
    iter 100 259689574162 = 1 ∧ iter 184 2337206167457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259689574162 ↔ P 2337206167457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 259689574162 = iter 183 2337206167457 := by
  decide +kernel
/-- Cell 18 at j = 1719: u = 93347 + 1719*524288 = 901344419, B = 519174385426, arrivals 166/115. -/
theorem cell18_arrivals :
    iter 166 519174385426 = 1 ∧ iter 115 4672569468833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519174385426 ↔ P 4672569468833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 519174385426 ≠ iter k 4672569468833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1719: u = 409824419 + 1719*452984832 = 779090750627, B = 448756272361234, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 448756272361234 = 1 ∧ iter 190 4038806451251105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448756272361234 ↔ P 4038806451251105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 533. -/
theorem cell28_meet : iter 168 448756272361234 = iter 168 4038806451251105 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1719: [0, 1, 3, 6, 7, 9, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1980370 ≠ iter k 17823329 ∧
    iter k 3961234 ≠ iter k 35651105 ∧
    iter k 15848722 ≠ iter k 142638497 ∧
    iter k 126795538 ≠ iter k 1141159841 ∧
    iter k 253497106 ≠ iter k 2281473953 ∧
    iter k 1014296338 ≠ iter k 9128667041 ∧
    iter k 16224382738 ≠ iter k 146019444641 ∧
    iter k 32451620626 ≠ iter k 292064585633 ∧
    iter k 519174385426 ≠ iter k 4672569468833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1719
