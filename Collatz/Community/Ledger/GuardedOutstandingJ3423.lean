set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3423.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3423, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3423 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3423.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3423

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










/-- Cell 0 at j = 3423: u = 0 + 3423*2 = 6846, B = 3943378, arrivals 133/84. -/
theorem cell0_arrivals :
    iter 133 3943378 = 1 ∧ iter 84 35490401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3943378 ↔ P 35490401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3943378 ≠ iter k 35490401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3423: u = 1 + 3423*4 = 13693, B = 7887250, arrivals 85/188. -/
theorem cell1_arrivals :
    iter 85 7887250 = 1 ∧ iter 188 70985249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7887250 ↔ P 70985249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7887250 ≠ iter k 70985249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3423: u = 7 + 3423*8 = 27391, B = 15777298, arrivals 100/208. -/
theorem cell2_arrivals :
    iter 100 15777298 = 1 ∧ iter 208 141995681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15777298 ↔ P 141995681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 15777298 = iter 207 141995681 := by
  decide +kernel
/-- Cell 3 at j = 3423: u = 11 + 3423*16 = 54779, B = 31552786, arrivals 209/144. -/
theorem cell3_arrivals :
    iter 209 31552786 = 1 ∧ iter 144 283975073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31552786 ↔ P 283975073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31552786 ≠ iter k 283975073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3423: u = 19 + 3423*32 = 109555, B = 63103762, arrivals 126/118. -/
theorem cell4_arrivals :
    iter 126 63103762 = 1 ∧ iter 118 567933857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63103762 ↔ P 567933857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 63103762 = iter 125 567933857 := by
  decide +kernel
/-- Cell 5 at j = 3423: u = 3 + 3423*64 = 219075, B = 126187282, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 126187282 = 1 ∧ iter 165 1135685537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126187282 ↔ P 1135685537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 2845631. -/
theorem cell5_meet : iter 34 126187282 = iter 34 1135685537 := by
  decide +kernel
/-- Cell 6 at j = 3423: u = 99 + 3423*128 = 438243, B = 252428050, arrivals 120/147. -/
theorem cell6_arrivals :
    iter 120 252428050 = 1 ∧ iter 147 2271852449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252428050 ↔ P 2271852449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252428050 ≠ iter k 2271852449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3423: u = 35 + 3423*256 = 876323, B = 504762130, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 504762130 = 1 ∧ iter 148 4542859169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504762130 ↔ P 4542859169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 113699720. -/
theorem cell7_meet : iter 18 504762130 = iter 18 4542859169 := by
  decide +kernel
/-- Cell 8 at j = 3423: u = 419 + 3423*512 = 1752995, B = 1009725202, arrivals 214/195. -/
theorem cell8_arrivals :
    iter 214 1009725202 = 1 ∧ iter 195 9087526817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009725202 ↔ P 9087526817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1009725202 ≠ iter k 9087526817 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3423: u = 675 + 3423*1024 = 3505827, B = 2019356434, arrivals 196/123. -/
theorem cell9_arrivals :
    iter 196 2019356434 = 1 ∧ iter 123 18174207905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2019356434 ↔ P 18174207905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2019356434 ≠ iter k 18174207905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3423: u = 163 + 3423*2048 = 7010467, B = 4038029074, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 4038029074 = 1 ∧ iter 108 36342261665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4038029074 ↔ P 36342261665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 1505. -/
theorem cell10_meet : iter 80 4038029074 = iter 80 36342261665 := by
  decide +kernel
/-- Cell 11 at j = 3423: u = 1187 + 3423*4096 = 14021795, B = 8076554002, arrivals 179/109. -/
theorem cell11_arrivals :
    iter 179 8076554002 = 1 ∧ iter 109 72688986017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8076554002 ↔ P 72688986017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8076554002 = iter 178 72688986017 := by
  decide +kernel
/-- Cell 12 at j = 3423: u = 7331 + 3423*8192 = 28048547, B = 16155963154, arrivals 218/218. -/
theorem cell12_arrivals :
    iter 218 16155963154 = 1 ∧ iter 218 145403668385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16155963154 ↔ P 145403668385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 135, value 929. -/
theorem cell12_meet : iter 135 16155963154 = iter 135 145403668385 := by
  decide +kernel
/-- Cell 13 at j = 3423: u = 3235 + 3423*16384 = 56085667, B = 32305344274, arrivals 181/173. -/
theorem cell13_arrivals :
    iter 181 32305344274 = 1 ∧ iter 173 290748098465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32305344274 ↔ P 290748098465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 32305344274 = iter 180 290748098465 := by
  decide +kernel
/-- Cell 14 at j = 3423: u = 11427 + 3423*32768 = 112176291, B = 64613543698, arrivals 247/182. -/
theorem cell14_arrivals :
    iter 247 64613543698 = 1 ∧ iter 182 581521893281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64613543698 ↔ P 581521893281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64613543698 ≠ iter k 581521893281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3423: u = 27811 + 3423*131072 = 448687267, B = 258443865874, arrivals 176/165. -/
theorem cell16_arrivals :
    iter 176 258443865874 = 1 ∧ iter 165 2325994792865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258443865874 ↔ P 2325994792865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258443865874 ≠ iter k 2325994792865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3423: u = 224419 + 3423*262144 = 897543331, B = 516984958738, arrivals 231/261. -/
theorem cell17_arrivals :
    iter 231 516984958738 = 1 ∧ iter 261 4652864628641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516984958738 ↔ P 4652864628641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 260, value 2. -/
theorem cell17_meet : iter 260 516984958738 = iter 260 4652864628641 := by
  decide +kernel
/-- Cell 18 at j = 3423: u = 93347 + 3423*524288 = 1794731171, B = 1033765154578, arrivals 132/151. -/
theorem cell18_arrivals :
    iter 132 1033765154578 = 1 ∧ iter 151 9303886391201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033765154578 ↔ P 9303886391201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1033765154578 ≠ iter k 9303886391201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3423: u = 409824419 + 3423*452984832 = 1550976904355, B = 893362696908562, arrivals 205/275. -/
theorem cell28_arrivals :
    iter 205 893362696908562 = 1 ∧ iter 275 8040264272177057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893362696908562 ↔ P 8040264272177057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 893362696908562 = iter 274 8040264272177057 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3423: [0, 1, 3, 6, 8, 9, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3943378 ≠ iter k 35490401 ∧
    iter k 7887250 ≠ iter k 70985249 ∧
    iter k 31552786 ≠ iter k 283975073 ∧
    iter k 252428050 ≠ iter k 2271852449 ∧
    iter k 1009725202 ≠ iter k 9087526817 ∧
    iter k 2019356434 ≠ iter k 18174207905 ∧
    iter k 64613543698 ≠ iter k 581521893281 ∧
    iter k 258443865874 ≠ iter k 2325994792865 ∧
    iter k 1033765154578 ≠ iter k 9303886391201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3423
