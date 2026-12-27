set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 96.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 96, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 96 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 96.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ96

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










/-- Cell 0 at j = 96: u = 0 + 96*2 = 192, B = 110674, arrivals 63/82. -/
theorem cell0_arrivals :
    iter 63 110674 = 1 ∧ iter 82 996065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110674 ↔ P 996065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 110674 ≠ iter k 996065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 96: u = 1 + 96*4 = 385, B = 221842, arrivals 140/64. -/
theorem cell1_arrivals :
    iter 140 221842 = 1 ∧ iter 64 1996577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221842 ↔ P 1996577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 221842 = iter 139 1996577 := by
  decide +kernel
/-- Cell 2 at j = 96: u = 7 + 96*8 = 775, B = 446482, arrivals 65/149. -/
theorem cell2_arrivals :
    iter 65 446482 = 1 ∧ iter 149 4018337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446482 ↔ P 4018337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 446482 = iter 148 4018337 := by
  decide +kernel
/-- Cell 3 at j = 96: u = 11 + 96*16 = 1547, B = 891154, arrivals 80/80. -/
theorem cell3_arrivals :
    iter 80 891154 = 1 ∧ iter 80 8020385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891154 ↔ P 8020385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 38153. -/
theorem cell3_meet : iter 41 891154 = iter 41 8020385 := by
  decide +kernel
/-- Cell 4 at j = 96: u = 19 + 96*32 = 3091, B = 1780498, arrivals 105/132. -/
theorem cell4_arrivals :
    iter 105 1780498 = 1 ∧ iter 132 16024481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1780498 ↔ P 16024481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1780498 ≠ iter k 16024481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 96: u = 3 + 96*64 = 6147, B = 3540754, arrivals 52/52. -/
theorem cell5_arrivals :
    iter 52 3540754 = 1 ∧ iter 52 31866785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3540754 ↔ P 31866785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 598178. -/
theorem cell5_meet : iter 20 3540754 = iter 20 31866785 := by
  decide +kernel
/-- Cell 6 at j = 96: u = 99 + 96*128 = 12387, B = 7134994, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 7134994 = 1 ∧ iter 115 64214945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7134994 ↔ P 64214945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 47675. -/
theorem cell6_meet : iter 31 7134994 = iter 31 64214945 := by
  decide +kernel
/-- Cell 7 at j = 96: u = 35 + 96*256 = 24611, B = 14176018, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 14176018 = 1 ∧ iter 84 127584161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14176018 ↔ P 127584161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1419203. -/
theorem cell7_meet : iter 16 14176018 = iter 16 127584161 := by
  decide +kernel
/-- Cell 8 at j = 96: u = 419 + 96*512 = 49571, B = 28552978, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 28552978 = 1 ∧ iter 109 256976801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28552978 ↔ P 256976801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 2143892. -/
theorem cell8_meet : iter 18 28552978 = iter 18 256976801 := by
  decide +kernel
/-- Cell 9 at j = 96: u = 675 + 96*1024 = 98979, B = 57011986, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 57011986 = 1 ∧ iter 102 513107873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57011986 ↔ P 513107873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 45200. -/
theorem cell9_meet : iter 42 57011986 = iter 42 513107873 := by
  decide +kernel
/-- Cell 10 at j = 96: u = 163 + 96*2048 = 196771, B = 113340178, arrivals 73/157. -/
theorem cell10_arrivals :
    iter 73 113340178 = 1 ∧ iter 157 1020061601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113340178 ↔ P 1020061601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 113340178 = iter 156 1020061601 := by
  decide +kernel
/-- Cell 11 at j = 96: u = 1187 + 96*4096 = 394403, B = 227176210, arrivals 169/104. -/
theorem cell11_arrivals :
    iter 169 227176210 = 1 ∧ iter 104 2044585889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227176210 ↔ P 2044585889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 227176210 ≠ iter k 2044585889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 96: u = 7331 + 96*8192 = 793763, B = 457207570, arrivals 75/140. -/
theorem cell12_arrivals :
    iter 75 457207570 = 1 ∧ iter 140 4114868129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457207570 ↔ P 4114868129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 457207570 ≠ iter k 4114868129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 96: u = 3235 + 96*16384 = 1576099, B = 907833106, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 907833106 = 1 ∧ iter 114 8170497953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907833106 ↔ P 8170497953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 359867. -/
theorem cell13_meet : iter 43 907833106 = iter 43 8170497953 := by
  decide +kernel
/-- Cell 14 at j = 96: u = 11427 + 96*32768 = 3157155, B = 1818521362, arrivals 153/180. -/
theorem cell14_arrivals :
    iter 153 1818521362 = 1 ∧ iter 180 16366692257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1818521362 ↔ P 16366692257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1818521362 ≠ iter k 16366692257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 96: u = 27811 + 96*131072 = 12610723, B = 7263776530, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 7263776530 = 1 ∧ iter 182 65373988769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7263776530 ↔ P 65373988769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 48701. -/
theorem cell16_meet : iter 79 7263776530 = iter 79 65373988769 := by
  decide +kernel
/-- Cell 17 at j = 96: u = 224419 + 96*262144 = 25390243, B = 14624780050, arrivals 183/164. -/
theorem cell17_arrivals :
    iter 183 14624780050 = 1 ∧ iter 164 131623020449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14624780050 ↔ P 131623020449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 14624780050 ≠ iter k 131623020449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 96: u = 93347 + 96*524288 = 50424995, B = 29044797202, arrivals 222/157. -/
theorem cell18_arrivals :
    iter 222 29044797202 = 1 ∧ iter 157 261403174817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29044797202 ↔ P 261403174817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 29044797202 ≠ iter k 261403174817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 96: u = 409824419 + 96*452984832 = 43896368291, B = 25284308135698, arrivals 151/227. -/
theorem cell28_arrivals :
    iter 151 25284308135698 = 1 ∧ iter 227 227558773221281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25284308135698 ↔ P 227558773221281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 25284308135698 = iter 226 227558773221281 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 96: [0, 4, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 110674 ≠ iter k 996065 ∧
    iter k 1780498 ≠ iter k 16024481 ∧
    iter k 227176210 ≠ iter k 2044585889 ∧
    iter k 457207570 ≠ iter k 4114868129 ∧
    iter k 1818521362 ≠ iter k 16366692257 ∧
    iter k 14624780050 ≠ iter k 131623020449 ∧
    iter k 29044797202 ≠ iter k 261403174817 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ96
