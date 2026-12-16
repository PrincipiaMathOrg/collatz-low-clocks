set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 348.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 348, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 348 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 348.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ348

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










/-- Cell 0 at j = 348: u = 0 + 348*2 = 696, B = 400978, arrivals 106/95. -/
theorem cell0_arrivals :
    iter 106 400978 = 1 ∧ iter 95 3608801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400978 ↔ P 3608801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 400978 ≠ iter k 3608801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 348: u = 1 + 348*4 = 1393, B = 802450, arrivals 69/126. -/
theorem cell1_arrivals :
    iter 69 802450 = 1 ∧ iter 126 7222049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802450 ↔ P 7222049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 802450 ≠ iter k 7222049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 348: u = 7 + 348*8 = 2791, B = 1607698, arrivals 108/97. -/
theorem cell2_arrivals :
    iter 108 1607698 = 1 ∧ iter 97 14469281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1607698 ↔ P 14469281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1607698 ≠ iter k 14469281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 348: u = 11 + 348*16 = 5579, B = 3213586, arrivals 90/136. -/
theorem cell3_arrivals :
    iter 90 3213586 = 1 ∧ iter 136 28922273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3213586 ↔ P 28922273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 3213586 = iter 135 28922273 := by
  decide +kernel
/-- Cell 4 at j = 348: u = 19 + 348*32 = 11155, B = 6425362, arrivals 67/99. -/
theorem cell4_arrivals :
    iter 67 6425362 = 1 ∧ iter 99 57828257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6425362 ↔ P 57828257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 6425362 = iter 98 57828257 := by
  decide +kernel
/-- Cell 5 at j = 348: u = 3 + 348*64 = 22275, B = 12830482, arrivals 57/157. -/
theorem cell5_arrivals :
    iter 57 12830482 = 1 ∧ iter 157 115474337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12830482 ↔ P 115474337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 12830482 = iter 156 115474337 := by
  decide +kernel
/-- Cell 6 at j = 348: u = 99 + 348*128 = 44643, B = 25714450, arrivals 85/69. -/
theorem cell6_arrivals :
    iter 85 25714450 = 1 ∧ iter 69 231430049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25714450 ↔ P 231430049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 84, value 2. -/
theorem cell6_meet : iter 84 25714450 = iter 84 231430049 := by
  decide +kernel
/-- Cell 7 at j = 348: u = 35 + 348*256 = 89123, B = 51334930, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 51334930 = 1 ∧ iter 102 462014369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51334930 ↔ P 462014369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5139290. -/
theorem cell7_meet : iter 16 51334930 = iter 16 462014369 := by
  decide +kernel
/-- Cell 8 at j = 348: u = 419 + 348*512 = 178595, B = 102870802, arrivals 179/141. -/
theorem cell8_arrivals :
    iter 179 102870802 = 1 ∧ iter 141 925837217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102870802 ↔ P 925837217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 102870802 = iter 178 925837217 := by
  decide +kernel
/-- Cell 9 at j = 348: u = 675 + 348*1024 = 357027, B = 205647634, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 205647634 = 1 ∧ iter 180 1850828705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205647634 ↔ P 1850828705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 3257084. -/
theorem cell9_meet : iter 25 205647634 = iter 25 1850828705 := by
  decide +kernel
/-- Cell 10 at j = 348: u = 163 + 348*2048 = 712867, B = 410611474, arrivals 105/189. -/
theorem cell10_arrivals :
    iter 105 410611474 = 1 ∧ iter 189 3695503265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410611474 ↔ P 3695503265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 410611474 = iter 188 3695503265 := by
  decide +kernel
/-- Cell 11 at j = 348: u = 1187 + 348*4096 = 1426595, B = 821718802, arrivals 74/125. -/
theorem cell11_arrivals :
    iter 74 821718802 = 1 ∧ iter 125 7395469217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821718802 ↔ P 7395469217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 821718802 ≠ iter k 7395469217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 348: u = 7331 + 348*8192 = 2858147, B = 1646292754, arrivals 107/202. -/
theorem cell12_arrivals :
    iter 107 1646292754 = 1 ∧ iter 202 14816634785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1646292754 ↔ P 14816634785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1646292754 ≠ iter k 14816634785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 348: u = 3235 + 348*16384 = 5704867, B = 3286003474, arrivals 92/130. -/
theorem cell13_arrivals :
    iter 92 3286003474 = 1 ∧ iter 130 29574031265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3286003474 ↔ P 29574031265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 2. -/
theorem cell13_meet : iter 129 3286003474 = iter 129 29574031265 := by
  decide +kernel
/-- Cell 14 at j = 348: u = 11427 + 348*32768 = 11414691, B = 6574862098, arrivals 109/185. -/
theorem cell14_arrivals :
    iter 109 6574862098 = 1 ∧ iter 185 59173758881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6574862098 ↔ P 59173758881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 6574862098 = iter 184 59173758881 := by
  decide +kernel
/-- Cell 16 at j = 348: u = 27811 + 348*131072 = 45640867, B = 26289139474, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 26289139474 = 1 ∧ iter 149 236602255265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26289139474 ↔ P 236602255265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 7067. -/
theorem cell16_meet : iter 109 26289139474 = iter 109 236602255265 := by
  decide +kernel
/-- Cell 17 at j = 348: u = 224419 + 348*262144 = 91450531, B = 52675505938, arrivals 112/150. -/
theorem cell17_arrivals :
    iter 112 52675505938 = 1 ∧ iter 150 474079553441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52675505938 ↔ P 474079553441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 52675505938 = iter 149 474079553441 := by
  decide +kernel
/-- Cell 18 at j = 348: u = 93347 + 348*524288 = 182545571, B = 105146248978, arrivals 132/151. -/
theorem cell18_arrivals :
    iter 132 105146248978 = 1 ∧ iter 151 946316240801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105146248978 ↔ P 946316240801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 105146248978 ≠ iter k 946316240801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 348: u = 409824419 + 348*452984832 = 158048545955, B = 91035962470162, arrivals 240/335. -/
theorem cell28_arrivals :
    iter 240 91035962470162 = 1 ∧ iter 335 819323662231457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91035962470162 ↔ P 819323662231457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 91035962470162 ≠ iter k 819323662231457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 348: [0, 1, 2, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 400978 ≠ iter k 3608801 ∧
    iter k 802450 ≠ iter k 7222049 ∧
    iter k 1607698 ≠ iter k 14469281 ∧
    iter k 821718802 ≠ iter k 7395469217 ∧
    iter k 1646292754 ≠ iter k 14816634785 ∧
    iter k 105146248978 ≠ iter k 946316240801 ∧
    iter k 91035962470162 ≠ iter k 819323662231457 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ348
