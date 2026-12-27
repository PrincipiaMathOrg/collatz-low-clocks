set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2016.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2016, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2016 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2016.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2016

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










/-- Cell 0 at j = 2016: u = 0 + 2016*2 = 4032, B = 2322514, arrivals 99/183. -/
theorem cell0_arrivals :
    iter 99 2322514 = 1 ∧ iter 183 20902625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2322514 ↔ P 20902625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 182, value 2. -/
theorem cell0_meet : iter 182 2322514 = iter 182 20902625 := by
  decide +kernel
/-- Cell 1 at j = 2016: u = 1 + 2016*4 = 8065, B = 4645522, arrivals 119/89. -/
theorem cell1_arrivals :
    iter 119 4645522 = 1 ∧ iter 89 41809697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4645522 ↔ P 41809697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4645522 = iter 118 41809697 := by
  decide +kernel
/-- Cell 2 at j = 2016: u = 7 + 2016*8 = 16135, B = 9293842, arrivals 63/147. -/
theorem cell2_arrivals :
    iter 63 9293842 = 1 ∧ iter 147 83644577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9293842 ↔ P 83644577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9293842 = iter 146 83644577 := by
  decide +kernel
/-- Cell 3 at j = 2016: u = 11 + 2016*16 = 32267, B = 18585874, arrivals 113/110. -/
theorem cell3_arrivals :
    iter 113 18585874 = 1 ∧ iter 110 167272865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18585874 ↔ P 167272865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18585874 ≠ iter k 167272865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2016: u = 19 + 2016*32 = 64531, B = 37169938, arrivals 122/122. -/
theorem cell4_arrivals :
    iter 122 37169938 = 1 ∧ iter 122 334529441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37169938 ↔ P 334529441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 628661. -/
theorem cell4_meet : iter 36 37169938 = iter 36 334529441 := by
  decide +kernel
/-- Cell 5 at j = 2016: u = 3 + 2016*64 = 129027, B = 74319634, arrivals 112/131. -/
theorem cell5_arrivals :
    iter 112 74319634 = 1 ∧ iter 131 668876705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74319634 ↔ P 668876705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74319634 ≠ iter k 668876705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2016: u = 99 + 2016*128 = 258147, B = 148692754, arrivals 124/170. -/
theorem cell6_arrivals :
    iter 124 148692754 = 1 ∧ iter 170 1338234785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148692754 ↔ P 1338234785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 148692754 = iter 169 1338234785 := by
  decide +kernel
/-- Cell 7 at j = 2016: u = 35 + 2016*256 = 516131, B = 297291538, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 297291538 = 1 ∧ iter 133 2675623841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297291538 ↔ P 2675623841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29762723. -/
theorem cell7_meet : iter 16 297291538 = iter 16 2675623841 := by
  decide +kernel
/-- Cell 8 at j = 2016: u = 419 + 2016*512 = 1032611, B = 594784018, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 594784018 = 1 ∧ iter 115 5353056161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594784018 ↔ P 5353056161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 44659172. -/
theorem cell8_meet : iter 18 594784018 = iter 18 5353056161 := by
  decide +kernel
/-- Cell 9 at j = 2016: u = 675 + 2016*1024 = 2065059, B = 1189474066, arrivals 127/154. -/
theorem cell9_arrivals :
    iter 127 1189474066 = 1 ∧ iter 154 10705266593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189474066 ↔ P 10705266593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1189474066 ≠ iter k 10705266593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2016: u = 163 + 2016*2048 = 4128931, B = 2378264338, arrivals 98/193. -/
theorem cell10_arrivals :
    iter 98 2378264338 = 1 ∧ iter 193 21404379041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2378264338 ↔ P 21404379041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2378264338 ≠ iter k 21404379041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2016: u = 1187 + 2016*4096 = 8258723, B = 4757024530, arrivals 121/99. -/
theorem cell11_arrivals :
    iter 121 4757024530 = 1 ∧ iter 99 42813220769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4757024530 ↔ P 42813220769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 120, value 2. -/
theorem cell11_meet : iter 120 4757024530 = iter 120 42813220769 := by
  decide +kernel
/-- Cell 12 at j = 2016: u = 7331 + 2016*8192 = 16522403, B = 9516904210, arrivals 222/168. -/
theorem cell12_arrivals :
    iter 222 9516904210 = 1 ∧ iter 168 85652137889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9516904210 ↔ P 85652137889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9516904210 = iter 221 85652137889 := by
  decide +kernel
/-- Cell 13 at j = 2016: u = 3235 + 2016*16384 = 33033379, B = 19027226386, arrivals 139/204. -/
theorem cell13_arrivals :
    iter 139 19027226386 = 1 ∧ iter 204 171245037473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19027226386 ↔ P 171245037473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19027226386 ≠ iter k 171245037473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2016: u = 11427 + 2016*32768 = 66071715, B = 38057307922, arrivals 121/262. -/
theorem cell14_arrivals :
    iter 121 38057307922 = 1 ∧ iter 262 342515771297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38057307922 ↔ P 342515771297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38057307922 ≠ iter k 342515771297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2016: u = 27811 + 2016*131072 = 264268963, B = 152218922770, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 152218922770 = 1 ∧ iter 161 1369970304929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152218922770 ↔ P 1369970304929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 77, value 4082141. -/
theorem cell16_meet : iter 77 152218922770 = iter 77 1369970304929 := by
  decide +kernel
/-- Cell 17 at j = 2016: u = 224419 + 2016*262144 = 528706723, B = 304535072530, arrivals 162/124. -/
theorem cell17_arrivals :
    iter 162 304535072530 = 1 ∧ iter 124 2740815652769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304535072530 ↔ P 2740815652769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 304535072530 = iter 161 2740815652769 := by
  decide +kernel
/-- Cell 18 at j = 2016: u = 93347 + 2016*524288 = 1057057955, B = 608865382162, arrivals 125/125. -/
theorem cell18_arrivals :
    iter 125 608865382162 = 1 ∧ iter 125 5479788439457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608865382162 ↔ P 5479788439457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 37, value 190700363. -/
theorem cell18_meet : iter 37 608865382162 = iter 37 5479788439457 := by
  decide +kernel
/-- Cell 28 at j = 2016: u = 409824419 + 2016*452984832 = 913627245731, B = 526249293541138, arrivals 187/293. -/
theorem cell28_arrivals :
    iter 187 526249293541138 = 1 ∧ iter 293 4736243641870241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526249293541138 ↔ P 4736243641870241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 526249293541138 = iter 292 4736243641870241 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2016: [3, 5, 9, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18585874 ≠ iter k 167272865 ∧
    iter k 74319634 ≠ iter k 668876705 ∧
    iter k 1189474066 ≠ iter k 10705266593 ∧
    iter k 2378264338 ≠ iter k 21404379041 ∧
    iter k 19027226386 ≠ iter k 171245037473 ∧
    iter k 38057307922 ≠ iter k 342515771297 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2016
