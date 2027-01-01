set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3011.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3011, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3011 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3011.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3011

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










/-- Cell 0 at j = 3011: u = 0 + 3011*2 = 6022, B = 3468754, arrivals 71/71. -/
theorem cell0_arrivals :
    iter 71 3468754 = 1 ∧ iter 71 31218785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3468754 ↔ P 31218785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 2612. -/
theorem cell0_meet : iter 50 3468754 = iter 50 31218785 := by
  decide +kernel
/-- Cell 1 at j = 3011: u = 1 + 3011*4 = 12045, B = 6938002, arrivals 88/121. -/
theorem cell1_arrivals :
    iter 88 6938002 = 1 ∧ iter 121 62442017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6938002 ↔ P 62442017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6938002 ≠ iter k 62442017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3011: u = 7 + 3011*8 = 24095, B = 13878802, arrivals 127/92. -/
theorem cell2_arrivals :
    iter 127 13878802 = 1 ∧ iter 92 124909217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13878802 ↔ P 124909217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13878802 ≠ iter k 124909217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3011: u = 11 + 3011*16 = 48187, B = 27755794, arrivals 220/109. -/
theorem cell3_arrivals :
    iter 220 27755794 = 1 ∧ iter 109 249802145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27755794 ↔ P 249802145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27755794 ≠ iter k 249802145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3011: u = 19 + 3011*32 = 96371, B = 55509778, arrivals 110/94. -/
theorem cell4_arrivals :
    iter 110 55509778 = 1 ∧ iter 94 499588001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55509778 ↔ P 499588001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 55509778 = iter 109 499588001 := by
  decide +kernel
/-- Cell 5 at j = 3011: u = 3 + 3011*64 = 192707, B = 110999314, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 110999314 = 1 ∧ iter 92 998993825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110999314 ↔ P 998993825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 117335. -/
theorem cell5_meet : iter 40 110999314 = iter 40 998993825 := by
  decide +kernel
/-- Cell 6 at j = 3011: u = 99 + 3011*128 = 385507, B = 222052114, arrivals 223/96. -/
theorem cell6_arrivals :
    iter 223 222052114 = 1 ∧ iter 96 1998469025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222052114 ↔ P 1998469025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 222052114 ≠ iter k 1998469025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3011: u = 35 + 3011*256 = 770851, B = 444010258, arrivals 189/170. -/
theorem cell7_arrivals :
    iter 189 444010258 = 1 ∧ iter 170 3996092321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444010258 ↔ P 3996092321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 444010258 ≠ iter k 3996092321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3011: u = 419 + 3011*512 = 1542051, B = 888221458, arrivals 171/160. -/
theorem cell8_arrivals :
    iter 171 888221458 = 1 ∧ iter 160 7993993121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888221458 ↔ P 7993993121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 888221458 ≠ iter k 7993993121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3011: u = 675 + 3011*1024 = 3083939, B = 1776348946, arrivals 99/115. -/
theorem cell9_arrivals :
    iter 99 1776348946 = 1 ∧ iter 115 15987140513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1776348946 ↔ P 15987140513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 114, value 2. -/
theorem cell9_meet : iter 114 1776348946 = iter 114 15987140513 := by
  decide +kernel
/-- Cell 10 at j = 3011: u = 163 + 3011*2048 = 6166691, B = 3552014098, arrivals 173/127. -/
theorem cell10_arrivals :
    iter 173 3552014098 = 1 ∧ iter 127 31968126881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3552014098 ↔ P 31968126881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3552014098 = iter 172 31968126881 := by
  decide +kernel
/-- Cell 11 at j = 3011: u = 1187 + 3011*4096 = 12334243, B = 7104524050, arrivals 131/163. -/
theorem cell11_arrivals :
    iter 131 7104524050 = 1 ∧ iter 163 63940716449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7104524050 ↔ P 63940716449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7104524050 = iter 162 63940716449 := by
  decide +kernel
/-- Cell 12 at j = 3011: u = 7331 + 3011*8192 = 24673443, B = 14211903250, arrivals 83/148. -/
theorem cell12_arrivals :
    iter 83 14211903250 = 1 ∧ iter 148 127907129249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14211903250 ↔ P 127907129249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14211903250 ≠ iter k 127907129249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3011: u = 3235 + 3011*16384 = 49335459, B = 28417224466, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 28417224466 = 1 ∧ iter 133 255755020193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28417224466 ↔ P 255755020193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 2720. -/
theorem cell13_meet : iter 120 28417224466 = iter 120 255755020193 := by
  decide +kernel
/-- Cell 14 at j = 3011: u = 11427 + 3011*32768 = 98675875, B = 56837304082, arrivals 150/177. -/
theorem cell14_arrivals :
    iter 150 56837304082 = 1 ∧ iter 177 511535736737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56837304082 ↔ P 511535736737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56837304082 ≠ iter k 511535736737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3011: u = 27811 + 3011*131072 = 394685603, B = 227338907410, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 227338907410 = 1 ∧ iter 152 2046050166689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227338907410 ↔ P 2046050166689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 33794057. -/
theorem cell16_meet : iter 46 227338907410 = iter 46 2046050166689 := by
  decide +kernel
/-- Cell 17 at j = 3011: u = 224419 + 3011*262144 = 789540003, B = 454775041810, arrivals 180/137. -/
theorem cell17_arrivals :
    iter 180 454775041810 = 1 ∧ iter 137 4092975376289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454775041810 ↔ P 4092975376289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 454775041810 ≠ iter k 4092975376289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3011: u = 93347 + 3011*524288 = 1578724515, B = 909345320722, arrivals 170/311. -/
theorem cell18_arrivals :
    iter 170 909345320722 = 1 ∧ iter 311 8184107886497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909345320722 ↔ P 8184107886497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 909345320722 ≠ iter k 8184107886497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3011: u = 409824419 + 3011*452984832 = 1364347153571, B = 785863960456978, arrivals 232/308. -/
theorem cell28_arrivals :
    iter 232 785863960456978 = 1 ∧ iter 308 7072775644112801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785863960456978 ↔ P 7072775644112801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 307, value 2. -/
theorem cell28_meet : iter 307 785863960456978 = iter 307 7072775644112801 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3011: [1, 2, 3, 6, 7, 8, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6938002 ≠ iter k 62442017 ∧
    iter k 13878802 ≠ iter k 124909217 ∧
    iter k 27755794 ≠ iter k 249802145 ∧
    iter k 222052114 ≠ iter k 1998469025 ∧
    iter k 444010258 ≠ iter k 3996092321 ∧
    iter k 888221458 ≠ iter k 7993993121 ∧
    iter k 14211903250 ≠ iter k 127907129249 ∧
    iter k 56837304082 ≠ iter k 511535736737 ∧
    iter k 454775041810 ≠ iter k 4092975376289 ∧
    iter k 909345320722 ≠ iter k 8184107886497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3011
