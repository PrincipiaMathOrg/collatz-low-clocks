set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 894.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 894, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 894 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 894.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ894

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










/-- Cell 0 at j = 894: u = 0 + 894*2 = 1788, B = 1029970, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 1029970 = 1 ∧ iter 101 9269729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029970 ↔ P 9269729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 116003. -/
theorem cell0_meet : iter 19 1029970 = iter 19 9269729 := by
  decide +kernel
/-- Cell 1 at j = 894: u = 1 + 894*4 = 3577, B = 2060434, arrivals 167/137. -/
theorem cell1_arrivals :
    iter 167 2060434 = 1 ∧ iter 137 18543905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2060434 ↔ P 18543905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 166, value 2. -/
theorem cell1_meet : iter 166 2060434 = iter 166 18543905 := by
  decide +kernel
/-- Cell 2 at j = 894: u = 7 + 894*8 = 7159, B = 4123666, arrivals 73/111. -/
theorem cell2_arrivals :
    iter 73 4123666 = 1 ∧ iter 111 37112993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4123666 ↔ P 37112993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 4123666 = iter 110 37112993 := by
  decide +kernel
/-- Cell 3 at j = 894: u = 11 + 894*16 = 14315, B = 8245522, arrivals 123/112. -/
theorem cell3_arrivals :
    iter 123 8245522 = 1 ∧ iter 112 74209697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8245522 ↔ P 74209697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8245522 ≠ iter k 74209697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 894: u = 19 + 894*32 = 28627, B = 16489234, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 16489234 = 1 ∧ iter 132 148403105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16489234 ↔ P 148403105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 69722. -/
theorem cell4_meet : iter 38 16489234 = iter 38 148403105 := by
  decide +kernel
/-- Cell 5 at j = 894: u = 3 + 894*64 = 57219, B = 32958226, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 32958226 = 1 ∧ iter 133 296624033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32958226 ↔ P 296624033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 776. -/
theorem cell5_meet : iter 55 32958226 = iter 55 296624033 := by
  decide +kernel
/-- Cell 6 at j = 894: u = 99 + 894*128 = 114531, B = 65969938, arrivals 115/77. -/
theorem cell6_arrivals :
    iter 115 65969938 = 1 ∧ iter 77 593729441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65969938 ↔ P 593729441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 65969938 = iter 114 593729441 := by
  decide +kernel
/-- Cell 7 at j = 894: u = 35 + 894*256 = 228899, B = 131845906, arrivals 162/143. -/
theorem cell7_arrivals :
    iter 162 131845906 = 1 ∧ iter 143 1186613153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131845906 ↔ P 1186613153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 131845906 ≠ iter k 1186613153 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 894: u = 419 + 894*512 = 458147, B = 263892754, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 263892754 = 1 ∧ iter 117 2375034785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263892754 ↔ P 2375034785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 29721458. -/
theorem cell8_meet : iter 19 263892754 = iter 19 2375034785 := by
  decide +kernel
/-- Cell 9 at j = 894: u = 675 + 894*1024 = 916131, B = 527691538, arrivals 118/148. -/
theorem cell9_arrivals :
    iter 118 527691538 = 1 ∧ iter 148 4749223841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527691538 ↔ P 4749223841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 527691538 = iter 147 4749223841 := by
  decide +kernel
/-- Cell 10 at j = 894: u = 163 + 894*2048 = 1831075, B = 1054699282, arrivals 176/119. -/
theorem cell10_arrivals :
    iter 176 1054699282 = 1 ∧ iter 119 9492293537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054699282 ↔ P 9492293537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1054699282 ≠ iter k 9492293537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 894: u = 1187 + 894*4096 = 3663011, B = 2109894418, arrivals 147/215. -/
theorem cell11_arrivals :
    iter 147 2109894418 = 1 ∧ iter 215 18989049761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2109894418 ↔ P 18989049761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 2109894418 = iter 214 18989049761 := by
  decide +kernel
/-- Cell 12 at j = 894: u = 7331 + 894*8192 = 7330979, B = 4222643986, arrivals 151/151. -/
theorem cell12_arrivals :
    iter 151 4222643986 = 1 ∧ iter 151 38003795873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4222643986 ↔ P 38003795873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 1610543. -/
theorem cell12_meet : iter 70 4222643986 = iter 70 38003795873 := by
  decide +kernel
/-- Cell 13 at j = 894: u = 3235 + 894*16384 = 14650531, B = 8438705938, arrivals 152/168. -/
theorem cell13_arrivals :
    iter 152 8438705938 = 1 ∧ iter 168 75948353441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8438705938 ↔ P 75948353441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 8438705938 = iter 167 75948353441 := by
  decide +kernel
/-- Cell 14 at j = 894: u = 11427 + 894*32768 = 29306019, B = 16880267026, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 16880267026 = 1 ∧ iter 150 151922403233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16880267026 ↔ P 151922403233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 35810. -/
theorem cell14_meet : iter 87 16880267026 = iter 87 151922403233 := by
  decide +kernel
/-- Cell 16 at j = 894: u = 27811 + 894*131072 = 117206179, B = 67510759186, arrivals 220/90. -/
theorem cell16_arrivals :
    iter 220 67510759186 = 1 ∧ iter 90 607596832673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67510759186 ↔ P 607596832673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 67510759186 = iter 219 607596832673 := by
  decide +kernel
/-- Cell 17 at j = 894: u = 224419 + 894*262144 = 234581155, B = 135118745362, arrivals 248/229. -/
theorem cell17_arrivals :
    iter 248 135118745362 = 1 ∧ iter 229 1216068708257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135118745362 ↔ P 1216068708257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 135118745362 ≠ iter k 1216068708257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 894: u = 93347 + 894*524288 = 468806819, B = 270032727826, arrivals 154/230. -/
theorem cell18_arrivals :
    iter 154 270032727826 = 1 ∧ iter 230 2430294550433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270032727826 ↔ P 2430294550433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 270032727826 = iter 229 2430294550433 := by
  decide +kernel
/-- Cell 28 at j = 894: u = 409824419 + 894*452984832 = 405378264227, B = 233497880194834, arrivals 254/227. -/
theorem cell28_arrivals :
    iter 254 233497880194834 = 1 ∧ iter 227 2101480921753505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233497880194834 ↔ P 2101480921753505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 233497880194834 ≠ iter k 2101480921753505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 894: [3, 7, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8245522 ≠ iter k 74209697 ∧
    iter k 131845906 ≠ iter k 1186613153 ∧
    iter k 1054699282 ≠ iter k 9492293537 ∧
    iter k 135118745362 ≠ iter k 1216068708257 ∧
    iter k 233497880194834 ≠ iter k 2101480921753505 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ894
