set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4174.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4174, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4174 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4174.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4174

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










/-- Cell 0 at j = 4174: u = 0 + 4174*2 = 8348, B = 4808530, arrivals 135/181. -/
theorem cell0_arrivals :
    iter 135 4808530 = 1 ∧ iter 181 43276769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4808530 ↔ P 43276769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 4808530 = iter 180 43276769 := by
  decide +kernel
/-- Cell 1 at j = 4174: u = 1 + 4174*4 = 16697, B = 9617554, arrivals 98/55. -/
theorem cell1_arrivals :
    iter 98 9617554 = 1 ∧ iter 55 86557985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9617554 ↔ P 86557985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9617554 ≠ iter k 86557985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4174: u = 7 + 4174*8 = 33399, B = 19237906, arrivals 156/156. -/
theorem cell2_arrivals :
    iter 156 19237906 = 1 ∧ iter 156 173141153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19237906 ↔ P 173141153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 3098. -/
theorem cell2_meet : iter 76 19237906 = iter 76 173141153 := by
  decide +kernel
/-- Cell 3 at j = 4174: u = 11 + 4174*16 = 66795, B = 38474002, arrivals 157/184. -/
theorem cell3_arrivals :
    iter 157 38474002 = 1 ∧ iter 184 346266017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38474002 ↔ P 346266017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38474002 ≠ iter k 346266017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4174: u = 19 + 4174*32 = 133587, B = 76946194, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 76946194 = 1 ∧ iter 101 692515745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76946194 ↔ P 692515745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 4826. -/
theorem cell4_meet : iter 52 76946194 = iter 52 692515745 := by
  decide +kernel
/-- Cell 5 at j = 4174: u = 3 + 4174*64 = 267139, B = 153872146, arrivals 243/197. -/
theorem cell5_arrivals :
    iter 243 153872146 = 1 ∧ iter 197 1384849313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153872146 ↔ P 1384849313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 242, value 2. -/
theorem cell5_meet : iter 242 153872146 = iter 242 1384849313 := by
  decide +kernel
/-- Cell 6 at j = 4174: u = 99 + 4174*128 = 534371, B = 307797778, arrivals 160/187. -/
theorem cell6_arrivals :
    iter 160 307797778 = 1 ∧ iter 187 2770180001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307797778 ↔ P 2770180001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307797778 ≠ iter k 2770180001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4174: u = 35 + 4174*256 = 1068579, B = 615501586, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 615501586 = 1 ∧ iter 107 5539514273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615501586 ↔ P 5539514273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 8665265. -/
theorem cell7_meet : iter 22 615501586 = iter 22 5539514273 := by
  decide +kernel
/-- Cell 8 at j = 4174: u = 419 + 4174*512 = 2137507, B = 1231204114, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 1231204114 = 1 ∧ iter 162 11080837025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231204114 ↔ P 11080837025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 138666863. -/
theorem cell8_meet : iter 19 1231204114 = iter 19 11080837025 := by
  decide +kernel
/-- Cell 9 at j = 4174: u = 675 + 4174*1024 = 4274851, B = 2462314258, arrivals 109/182. -/
theorem cell9_arrivals :
    iter 109 2462314258 = 1 ∧ iter 182 22160828321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2462314258 ↔ P 22160828321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2462314258 ≠ iter k 22160828321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4174: u = 163 + 4174*2048 = 8548515, B = 4923944722, arrivals 107/129. -/
theorem cell10_arrivals :
    iter 107 4923944722 = 1 ∧ iter 129 44315502497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4923944722 ↔ P 44315502497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4923944722 = iter 128 44315502497 := by
  decide +kernel
/-- Cell 11 at j = 4174: u = 1187 + 4174*4096 = 17097891, B = 9848385298, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9848385298 = 1 ∧ iter 165 88635467681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9848385298 ↔ P 88635467681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 65804258. -/
theorem cell11_meet : iter 31 9848385298 = iter 31 88635467681 := by
  decide +kernel
/-- Cell 12 at j = 4174: u = 7331 + 4174*8192 = 34200739, B = 19699625746, arrivals 166/204. -/
theorem cell12_arrivals :
    iter 166 19699625746 = 1 ∧ iter 204 177296631713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19699625746 ↔ P 177296631713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 19699625746 = iter 203 177296631713 := by
  decide +kernel
/-- Cell 13 at j = 4174: u = 3235 + 4174*16384 = 68390051, B = 39392669458, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 39392669458 = 1 ∧ iter 132 354534025121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39392669458 ↔ P 354534025121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 62461253. -/
theorem cell13_meet : iter 41 39392669458 = iter 41 354534025121 := by
  decide +kernel
/-- Cell 14 at j = 4174: u = 11427 + 4174*32768 = 136785059, B = 78788194066, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 78788194066 = 1 ∧ iter 133 709093746593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78788194066 ↔ P 709093746593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 110, value 3530. -/
theorem cell14_meet : iter 110 78788194066 = iter 110 709093746593 := by
  decide +kernel
/-- Cell 16 at j = 4174: u = 27811 + 4174*131072 = 547122339, B = 315142467346, arrivals 181/262. -/
theorem cell16_arrivals :
    iter 181 315142467346 = 1 ∧ iter 262 2836282206113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315142467346 ↔ P 2836282206113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 315142467346 ≠ iter k 2836282206113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4174: u = 224419 + 4174*262144 = 1094413475, B = 630382161682, arrivals 171/190. -/
theorem cell17_arrivals :
    iter 171 630382161682 = 1 ∧ iter 190 5673439455137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630382161682 ↔ P 5673439455137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 630382161682 ≠ iter k 5673439455137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4174: u = 93347 + 4174*524288 = 2188471459, B = 1260559560466, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1260559560466 = 1 ∧ iter 137 11345036044193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260559560466 ↔ P 11345036044193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 116, value 2648. -/
theorem cell18_meet : iter 116 1260559560466 = iter 116 11345036044193 := by
  decide +kernel
/-- Cell 28 at j = 4174: u = 409824419 + 4174*452984832 = 1891168513187, B = 1089313063595794, arrivals 204/215. -/
theorem cell28_arrivals :
    iter 204 1089313063595794 = 1 ∧ iter 215 9803817572362145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089313063595794 ↔ P 9803817572362145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1089313063595794 ≠ iter k 9803817572362145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4174: [1, 3, 6, 9, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9617554 ≠ iter k 86557985 ∧
    iter k 38474002 ≠ iter k 346266017 ∧
    iter k 307797778 ≠ iter k 2770180001 ∧
    iter k 2462314258 ≠ iter k 22160828321 ∧
    iter k 315142467346 ≠ iter k 2836282206113 ∧
    iter k 630382161682 ≠ iter k 5673439455137 ∧
    iter k 1089313063595794 ≠ iter k 9803817572362145 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4174
