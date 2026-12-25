set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1309.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1309, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1309 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1309.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1309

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










/-- Cell 0 at j = 1309: u = 0 + 1309*2 = 2618, B = 1508050, arrivals 146/173. -/
theorem cell0_arrivals :
    iter 146 1508050 = 1 ∧ iter 173 13572449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1508050 ↔ P 13572449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1508050 ≠ iter k 13572449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1309: u = 1 + 1309*4 = 5237, B = 3016594, arrivals 185/101. -/
theorem cell1_arrivals :
    iter 185 3016594 = 1 ∧ iter 101 27149345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3016594 ↔ P 27149345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 3016594 = iter 184 27149345 := by
  decide +kernel
/-- Cell 2 at j = 1309: u = 7 + 1309*8 = 10479, B = 6035986, arrivals 64/94. -/
theorem cell2_arrivals :
    iter 64 6035986 = 1 ∧ iter 94 54323873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6035986 ↔ P 54323873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 6035986 = iter 93 54323873 := by
  decide +kernel
/-- Cell 3 at j = 1309: u = 11 + 1309*16 = 20955, B = 12070162, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 12070162 = 1 ∧ iter 92 108631457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12070162 ↔ P 108631457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 764678. -/
theorem cell3_meet : iter 23 12070162 = iter 23 108631457 := by
  decide +kernel
/-- Cell 4 at j = 1309: u = 19 + 1309*32 = 41907, B = 24138514, arrivals 93/96. -/
theorem cell4_arrivals :
    iter 93 24138514 = 1 ∧ iter 96 217246625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24138514 ↔ P 217246625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24138514 ≠ iter k 217246625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1309: u = 3 + 1309*64 = 83779, B = 48256786, arrivals 113/162. -/
theorem cell5_arrivals :
    iter 113 48256786 = 1 ∧ iter 162 434311073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48256786 ↔ P 434311073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 48256786 ≠ iter k 434311073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1309: u = 99 + 1309*128 = 167651, B = 96567058, arrivals 125/117. -/
theorem cell6_arrivals :
    iter 125 96567058 = 1 ∧ iter 117 869103521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96567058 ↔ P 869103521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 96567058 = iter 124 869103521 := by
  decide +kernel
/-- Cell 7 at j = 1309: u = 35 + 1309*256 = 335139, B = 193040146, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 193040146 = 1 ∧ iter 118 1737361313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193040146 ↔ P 1737361313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 35, value 6529835. -/
theorem cell7_meet : iter 35 193040146 = iter 35 1737361313 := by
  decide +kernel
/-- Cell 8 at j = 1309: u = 419 + 1309*512 = 670627, B = 386281234, arrivals 116/100. -/
theorem cell8_arrivals :
    iter 116 386281234 = 1 ∧ iter 100 3476531105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386281234 ↔ P 3476531105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 115, value 2. -/
theorem cell8_meet : iter 115 386281234 = iter 115 3476531105 := by
  decide +kernel
/-- Cell 9 at j = 1309: u = 675 + 1309*1024 = 1341091, B = 772468498, arrivals 120/155. -/
theorem cell9_arrivals :
    iter 120 772468498 = 1 ∧ iter 155 6952216481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772468498 ↔ P 6952216481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 772468498 ≠ iter k 6952216481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1309: u = 163 + 1309*2048 = 2680995, B = 1544253202, arrivals 175/159. -/
theorem cell10_arrivals :
    iter 175 1544253202 = 1 ∧ iter 159 13898278817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1544253202 ↔ P 13898278817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 1544253202 = iter 174 13898278817 := by
  decide +kernel
/-- Cell 11 at j = 1309: u = 1187 + 1309*4096 = 5362851, B = 3089002258, arrivals 157/160. -/
theorem cell11_arrivals :
    iter 157 3089002258 = 1 ∧ iter 160 27801020321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3089002258 ↔ P 27801020321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3089002258 ≠ iter k 27801020321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1309: u = 7331 + 1309*8192 = 10730659, B = 6180859666, arrivals 104/326. -/
theorem cell12_arrivals :
    iter 104 6180859666 = 1 ∧ iter 326 55627736993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6180859666 ↔ P 55627736993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 325, value 2. -/
theorem cell12_meet : iter 325 6180859666 = iter 325 55627736993 := by
  decide +kernel
/-- Cell 13 at j = 1309: u = 3235 + 1309*16384 = 21449891, B = 12355137298, arrivals 105/105. -/
theorem cell13_arrivals :
    iter 105 12355137298 = 1 ∧ iter 105 111196235681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12355137298 ↔ P 111196235681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 46436456. -/
theorem cell13_meet : iter 35 12355137298 = iter 35 111196235681 := by
  decide +kernel
/-- Cell 14 at j = 1309: u = 11427 + 1309*32768 = 42904739, B = 24713129746, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 24713129746 = 1 ∧ iter 125 222418167713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24713129746 ↔ P 222418167713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 104494097. -/
theorem cell14_meet : iter 38 24713129746 = iter 38 222418167713 := by
  decide +kernel
/-- Cell 16 at j = 1309: u = 27811 + 1309*131072 = 171601059, B = 98842210066, arrivals 108/181. -/
theorem cell16_arrivals :
    iter 108 98842210066 = 1 ∧ iter 181 889579890593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98842210066 ↔ P 889579890593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 98842210066 ≠ iter k 889579890593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1309: u = 224419 + 1309*262144 = 343370915, B = 197781647122, arrivals 109/128. -/
theorem cell17_arrivals :
    iter 109 197781647122 = 1 ∧ iter 128 1780034824097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197781647122 ↔ P 1780034824097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 197781647122 ≠ iter k 1780034824097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1309: u = 93347 + 1309*524288 = 686386339, B = 395358531346, arrivals 110/229. -/
theorem cell18_arrivals :
    iter 110 395358531346 = 1 ∧ iter 229 3558226782113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395358531346 ↔ P 3558226782113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 395358531346 ≠ iter k 3558226782113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1309: u = 409824419 + 1309*452984832 = 593366969507, B = 341779374436114, arrivals 272/169. -/
theorem cell28_arrivals :
    iter 272 341779374436114 = 1 ∧ iter 169 3076014369925025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341779374436114 ↔ P 3076014369925025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 341779374436114 ≠ iter k 3076014369925025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1309: [0, 4, 5, 9, 11, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1508050 ≠ iter k 13572449 ∧
    iter k 24138514 ≠ iter k 217246625 ∧
    iter k 48256786 ≠ iter k 434311073 ∧
    iter k 772468498 ≠ iter k 6952216481 ∧
    iter k 3089002258 ≠ iter k 27801020321 ∧
    iter k 98842210066 ≠ iter k 889579890593 ∧
    iter k 197781647122 ≠ iter k 1780034824097 ∧
    iter k 395358531346 ≠ iter k 3558226782113 ∧
    iter k 341779374436114 ≠ iter k 3076014369925025 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1309
