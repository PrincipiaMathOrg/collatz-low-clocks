set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2098.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2098, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2098 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2098.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2098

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










/-- Cell 0 at j = 2098: u = 0 + 2098*2 = 4196, B = 2416978, arrivals 134/80. -/
theorem cell0_arrivals :
    iter 134 2416978 = 1 ∧ iter 80 21752801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416978 ↔ P 21752801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2416978 = iter 133 21752801 := by
  decide +kernel
/-- Cell 1 at j = 2098: u = 1 + 2098*4 = 8393, B = 4834450, arrivals 97/78. -/
theorem cell1_arrivals :
    iter 97 4834450 = 1 ∧ iter 78 43510049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4834450 ↔ P 43510049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4834450 ≠ iter k 43510049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2098: u = 7 + 2098*8 = 16791, B = 9671698, arrivals 79/220. -/
theorem cell2_arrivals :
    iter 79 9671698 = 1 ∧ iter 220 87045281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9671698 ↔ P 87045281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9671698 ≠ iter k 87045281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2098: u = 11 + 2098*16 = 33579, B = 19341586, arrivals 137/137. -/
theorem cell3_arrivals :
    iter 137 19341586 = 1 ∧ iter 137 174074273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19341586 ↔ P 174074273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 4652471. -/
theorem cell3_meet : iter 29 19341586 = iter 29 174074273 := by
  decide +kernel
/-- Cell 4 at j = 2098: u = 19 + 2098*32 = 67155, B = 38681362, arrivals 138/100. -/
theorem cell4_arrivals :
    iter 138 38681362 = 1 ∧ iter 100 348132257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38681362 ↔ P 348132257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 137, value 2. -/
theorem cell4_meet : iter 137 38681362 = iter 137 348132257 := by
  decide +kernel
/-- Cell 5 at j = 2098: u = 3 + 2098*64 = 134275, B = 77342482, arrivals 85/104. -/
theorem cell5_arrivals :
    iter 85 77342482 = 1 ∧ iter 104 696082337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77342482 ↔ P 696082337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77342482 ≠ iter k 696082337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2098: u = 99 + 2098*128 = 268643, B = 154738450, arrivals 159/289. -/
theorem cell6_arrivals :
    iter 159 154738450 = 1 ∧ iter 289 1392646049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154738450 ↔ P 1392646049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 288, value 2. -/
theorem cell6_meet : iter 288 154738450 = iter 288 1392646049 := by
  decide +kernel
/-- Cell 7 at j = 2098: u = 35 + 2098*256 = 537123, B = 309382930, arrivals 106/87. -/
theorem cell7_arrivals :
    iter 106 309382930 = 1 ∧ iter 87 2784446369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309382930 ↔ P 2784446369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 309382930 ≠ iter k 2784446369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2098: u = 419 + 2098*512 = 1074595, B = 618966802, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 618966802 = 1 ∧ iter 161 5570701217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618966802 ↔ P 5570701217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 104568590. -/
theorem cell8_meet : iter 20 618966802 = iter 20 5570701217 := by
  decide +kernel
/-- Cell 9 at j = 2098: u = 675 + 2098*1024 = 2149027, B = 1237839634, arrivals 89/143. -/
theorem cell9_arrivals :
    iter 89 1237839634 = 1 ∧ iter 143 11140556705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237839634 ↔ P 11140556705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1237839634 = iter 142 11140556705 := by
  decide +kernel
/-- Cell 10 at j = 2098: u = 163 + 2098*2048 = 4296867, B = 2474995474, arrivals 106/109. -/
theorem cell10_arrivals :
    iter 106 2474995474 = 1 ∧ iter 109 22274959265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474995474 ↔ P 22274959265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2474995474 ≠ iter k 22274959265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2098: u = 1187 + 2098*4096 = 8594595, B = 4950486802, arrivals 107/156. -/
theorem cell11_arrivals :
    iter 107 4950486802 = 1 ∧ iter 156 44554381217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4950486802 ↔ P 44554381217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4950486802 ≠ iter k 44554381217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2098: u = 7331 + 2098*8192 = 17194147, B = 9903828754, arrivals 203/230. -/
theorem cell12_arrivals :
    iter 203 9903828754 = 1 ∧ iter 230 89134458785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9903828754 ↔ P 89134458785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9903828754 ≠ iter k 89134458785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2098: u = 3235 + 2098*16384 = 34376867, B = 19801075474, arrivals 174/166. -/
theorem cell13_arrivals :
    iter 174 19801075474 = 1 ∧ iter 166 178209679265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19801075474 ↔ P 178209679265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 19801075474 = iter 173 178209679265 := by
  decide +kernel
/-- Cell 14 at j = 2098: u = 11427 + 2098*32768 = 68758691, B = 39605006098, arrivals 94/213. -/
theorem cell14_arrivals :
    iter 94 39605006098 = 1 ∧ iter 213 356445054881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39605006098 ↔ P 356445054881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39605006098 ≠ iter k 356445054881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2098: u = 27811 + 2098*131072 = 275016867, B = 158409715474, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 158409715474 = 1 ∧ iter 150 1425687439265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158409715474 ↔ P 1425687439265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 92, value 94511. -/
theorem cell16_meet : iter 92 158409715474 = iter 92 1425687439265 := by
  decide +kernel
/-- Cell 17 at j = 2098: u = 224419 + 2098*262144 = 550202531, B = 316916657938, arrivals 170/216. -/
theorem cell17_arrivals :
    iter 170 316916657938 = 1 ∧ iter 216 2852249921441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316916657938 ↔ P 2852249921441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 215, value 2. -/
theorem cell17_meet : iter 215 316916657938 = iter 215 2852249921441 := by
  decide +kernel
/-- Cell 18 at j = 2098: u = 93347 + 2098*524288 = 1100049571, B = 633628552978, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 633628552978 = 1 ∧ iter 152 5702656976801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633628552978 ↔ P 5702656976801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 17963. -/
theorem cell18_meet : iter 117 633628552978 = iter 117 5702656976801 := by
  decide +kernel
/-- Cell 28 at j = 2098: u = 409824419 + 2098*452984832 = 950772001955, B = 547644673126162, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 547644673126162 = 1 ∧ iter 176 4928802058135457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547644673126162 ↔ P 4928802058135457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 24449882600. -/
theorem cell28_meet : iter 62 547644673126162 = iter 62 4928802058135457 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2098: [1, 2, 5, 7, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4834450 ≠ iter k 43510049 ∧
    iter k 9671698 ≠ iter k 87045281 ∧
    iter k 77342482 ≠ iter k 696082337 ∧
    iter k 309382930 ≠ iter k 2784446369 ∧
    iter k 2474995474 ≠ iter k 22274959265 ∧
    iter k 4950486802 ≠ iter k 44554381217 ∧
    iter k 9903828754 ≠ iter k 89134458785 ∧
    iter k 39605006098 ≠ iter k 356445054881 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2098
