set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1742.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1742, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1742 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1742.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1742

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










/-- Cell 0 at j = 1742: u = 0 + 1742*2 = 3484, B = 2006866, arrivals 110/110. -/
theorem cell0_arrivals :
    iter 110 2006866 = 1 ∧ iter 110 18061793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2006866 ↔ P 18061793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 214550. -/
theorem cell0_meet : iter 27 2006866 = iter 27 18061793 := by
  decide +kernel
/-- Cell 1 at j = 1742: u = 1 + 1742*4 = 6969, B = 4014226, arrivals 168/160. -/
theorem cell1_arrivals :
    iter 168 4014226 = 1 ∧ iter 160 36128033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4014226 ↔ P 36128033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 4014226 = iter 167 36128033 := by
  decide +kernel
/-- Cell 2 at j = 1742: u = 7 + 1742*8 = 13943, B = 8031250, arrivals 104/150. -/
theorem cell2_arrivals :
    iter 104 8031250 = 1 ∧ iter 150 72281249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8031250 ↔ P 72281249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8031250 = iter 149 72281249 := by
  decide +kernel
/-- Cell 3 at j = 1742: u = 11 + 1742*16 = 27883, B = 16060690, arrivals 86/178. -/
theorem cell3_arrivals :
    iter 86 16060690 = 1 ∧ iter 178 144546209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16060690 ↔ P 144546209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 177, value 2. -/
theorem cell3_meet : iter 177 16060690 = iter 177 144546209 := by
  decide +kernel
/-- Cell 4 at j = 1742: u = 19 + 1742*32 = 55763, B = 32119570, arrivals 114/163. -/
theorem cell4_arrivals :
    iter 114 32119570 = 1 ∧ iter 163 289076129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32119570 ↔ P 289076129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32119570 ≠ iter k 289076129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1742: u = 3 + 1742*64 = 111491, B = 64218898, arrivals 115/256. -/
theorem cell5_arrivals :
    iter 115 64218898 = 1 ∧ iter 256 577970081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64218898 ↔ P 577970081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64218898 ≠ iter k 577970081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1742: u = 99 + 1742*128 = 223075, B = 128491282, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 128491282 = 1 ∧ iter 116 1156421537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128491282 ↔ P 1156421537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 85952. -/
theorem cell6_meet : iter 47 128491282 = iter 47 1156421537 := by
  decide +kernel
/-- Cell 7 at j = 1742: u = 35 + 1742*256 = 445987, B = 256888594, arrivals 71/155. -/
theorem cell7_arrivals :
    iter 71 256888594 = 1 ∧ iter 155 2311997345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256888594 ↔ P 2311997345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 154, value 2. -/
theorem cell7_meet : iter 154 256888594 = iter 154 2311997345 := by
  decide +kernel
/-- Cell 8 at j = 1742: u = 419 + 1742*512 = 892323, B = 513978130, arrivals 72/72. -/
theorem cell8_arrivals :
    iter 72 513978130 = 1 ∧ iter 72 4625803169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513978130 ↔ P 4625803169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 57887831. -/
theorem cell8_meet : iter 19 513978130 = iter 19 4625803169 := by
  decide +kernel
/-- Cell 9 at j = 1742: u = 675 + 1742*1024 = 1784483, B = 1027862290, arrivals 87/260. -/
theorem cell9_arrivals :
    iter 87 1027862290 = 1 ∧ iter 260 9250760609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027862290 ↔ P 9250760609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1027862290 ≠ iter k 9250760609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1742: u = 163 + 1742*2048 = 3567779, B = 2055040786, arrivals 120/280. -/
theorem cell10_arrivals :
    iter 120 2055040786 = 1 ∧ iter 280 18495367073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2055040786 ↔ P 18495367073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 279, value 2. -/
theorem cell10_meet : iter 279 2055040786 = iter 279 18495367073 := by
  decide +kernel
/-- Cell 11 at j = 1742: u = 1187 + 1742*4096 = 7136419, B = 4110577426, arrivals 151/121. -/
theorem cell11_arrivals :
    iter 151 4110577426 = 1 ∧ iter 121 36995196833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4110577426 ↔ P 36995196833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 4110577426 = iter 150 36995196833 := by
  decide +kernel
/-- Cell 12 at j = 1742: u = 7331 + 1742*8192 = 14277795, B = 8224010002, arrivals 114/198. -/
theorem cell12_arrivals :
    iter 114 8224010002 = 1 ∧ iter 198 74016090017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8224010002 ↔ P 74016090017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 8224010002 = iter 197 74016090017 := by
  decide +kernel
/-- Cell 13 at j = 1742: u = 3235 + 1742*16384 = 28544163, B = 16441437970, arrivals 123/188. -/
theorem cell13_arrivals :
    iter 123 16441437970 = 1 ∧ iter 188 147972941729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16441437970 ↔ P 147972941729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16441437970 ≠ iter k 147972941729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1742: u = 11427 + 1742*32768 = 57093283, B = 32885731090, arrivals 154/322. -/
theorem cell14_arrivals :
    iter 154 32885731090 = 1 ∧ iter 322 295971579809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32885731090 ↔ P 295971579809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 321, value 2. -/
theorem cell14_meet : iter 321 32885731090 = iter 321 295971579809 := by
  decide +kernel
/-- Cell 16 at j = 1742: u = 27811 + 1742*131072 = 228355235, B = 131532615442, arrivals 164/156. -/
theorem cell16_arrivals :
    iter 164 131532615442 = 1 ∧ iter 156 1183793538977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131532615442 ↔ P 1183793538977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 131532615442 = iter 163 1183793538977 := by
  decide +kernel
/-- Cell 17 at j = 1742: u = 224419 + 1742*262144 = 456879267, B = 263162457874, arrivals 100/165. -/
theorem cell17_arrivals :
    iter 100 263162457874 = 1 ∧ iter 165 2368462120865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263162457874 ↔ P 2368462120865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 263162457874 ≠ iter k 2368462120865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1742: u = 93347 + 1742*524288 = 913403043, B = 526120152850, arrivals 269/269. -/
theorem cell18_arrivals :
    iter 269 526120152850 = 1 ∧ iter 269 4735081375649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526120152850 ↔ P 4735081375649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 593892425. -/
theorem cell18_meet : iter 51 526120152850 = iter 51 4735081375649 := by
  decide +kernel
/-- Cell 28 at j = 1742: u = 409824419 + 1742*452984832 = 789509401763, B = 454757415415570, arrivals 171/255. -/
theorem cell28_arrivals :
    iter 171 454757415415570 = 1 ∧ iter 255 4092816738740129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454757415415570 ↔ P 4092816738740129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 454757415415570 = iter 254 4092816738740129 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1742: [4, 5, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32119570 ≠ iter k 289076129 ∧
    iter k 64218898 ≠ iter k 577970081 ∧
    iter k 1027862290 ≠ iter k 9250760609 ∧
    iter k 16441437970 ≠ iter k 147972941729 ∧
    iter k 263162457874 ≠ iter k 2368462120865 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1742
