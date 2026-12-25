set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2707.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2707, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2707 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2707.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2707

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










/-- Cell 0 at j = 2707: u = 0 + 2707*2 = 5414, B = 3118546, arrivals 63/120. -/
theorem cell0_arrivals :
    iter 63 3118546 = 1 ∧ iter 120 28066913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3118546 ↔ P 28066913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3118546 ≠ iter k 28066913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2707: u = 1 + 2707*4 = 10829, B = 6237586, arrivals 64/121. -/
theorem cell1_arrivals :
    iter 64 6237586 = 1 ∧ iter 121 56138273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6237586 ↔ P 56138273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6237586 ≠ iter k 56138273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2707: u = 7 + 2707*8 = 21663, B = 12477970, arrivals 92/106. -/
theorem cell2_arrivals :
    iter 92 12477970 = 1 ∧ iter 106 112301729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12477970 ↔ P 112301729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 12477970 = iter 105 112301729 := by
  decide +kernel
/-- Cell 3 at j = 2707: u = 11 + 2707*16 = 43323, B = 24954130, arrivals 131/93. -/
theorem cell3_arrivals :
    iter 131 24954130 = 1 ∧ iter 93 224587169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24954130 ↔ P 224587169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 24954130 = iter 130 224587169 := by
  decide +kernel
/-- Cell 4 at j = 2707: u = 19 + 2707*32 = 86643, B = 49906450, arrivals 124/94. -/
theorem cell4_arrivals :
    iter 124 49906450 = 1 ∧ iter 94 449158049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49906450 ↔ P 449158049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 49906450 = iter 123 449158049 := by
  decide +kernel
/-- Cell 5 at j = 2707: u = 3 + 2707*64 = 173251, B = 99792658, arrivals 198/198. -/
theorem cell5_arrivals :
    iter 198 99792658 = 1 ∧ iter 198 898133921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99792658 ↔ P 898133921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 3375614. -/
theorem cell5_meet : iter 35 99792658 = iter 35 898133921 := by
  decide +kernel
/-- Cell 6 at j = 2707: u = 99 + 2707*128 = 346595, B = 199638802, arrivals 96/194. -/
theorem cell6_arrivals :
    iter 96 199638802 = 1 ∧ iter 194 1796749217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199638802 ↔ P 1796749217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 199638802 = iter 193 1796749217 := by
  decide +kernel
/-- Cell 7 at j = 2707: u = 35 + 2707*256 = 693027, B = 399183634, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 399183634 = 1 ∧ iter 146 3592652705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399183634 ↔ P 3592652705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 134876603. -/
theorem cell7_meet : iter 19 399183634 = iter 19 3592652705 := by
  decide +kernel
/-- Cell 8 at j = 2707: u = 419 + 2707*512 = 1386403, B = 798568210, arrivals 98/350. -/
theorem cell8_arrivals :
    iter 98 798568210 = 1 ∧ iter 350 7187113889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798568210 ↔ P 7187113889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 349, value 2. -/
theorem cell8_meet : iter 349 798568210 = iter 349 7187113889 := by
  decide +kernel
/-- Cell 9 at j = 2707: u = 675 + 2707*1024 = 2772643, B = 1597042450, arrivals 113/167. -/
theorem cell9_arrivals :
    iter 113 1597042450 = 1 ∧ iter 167 14373382049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1597042450 ↔ P 14373382049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1597042450 = iter 166 14373382049 := by
  decide +kernel
/-- Cell 10 at j = 2707: u = 163 + 2707*2048 = 5544099, B = 3193401106, arrivals 268/119. -/
theorem cell10_arrivals :
    iter 268 3193401106 = 1 ∧ iter 119 28740609953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3193401106 ↔ P 28740609953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3193401106 ≠ iter k 28740609953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2707: u = 1187 + 2707*4096 = 11089059, B = 6387298066, arrivals 177/166. -/
theorem cell11_arrivals :
    iter 177 6387298066 = 1 ∧ iter 166 57485682593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6387298066 ↔ P 57485682593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6387298066 ≠ iter k 57485682593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2707: u = 7331 + 2707*8192 = 22183075, B = 12777451282, arrivals 102/243. -/
theorem cell12_arrivals :
    iter 102 12777451282 = 1 ∧ iter 243 114997061537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12777451282 ↔ P 114997061537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12777451282 ≠ iter k 114997061537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2707: u = 3235 + 2707*16384 = 44354723, B = 25548320530, arrivals 122/206. -/
theorem cell13_arrivals :
    iter 122 25548320530 = 1 ∧ iter 206 229934884769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25548320530 ↔ P 229934884769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 25548320530 = iter 205 229934884769 := by
  decide +kernel
/-- Cell 14 at j = 2707: u = 11427 + 2707*32768 = 88714403, B = 51099496210, arrivals 123/202. -/
theorem cell14_arrivals :
    iter 123 51099496210 = 1 ∧ iter 202 459895465889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51099496210 ↔ P 459895465889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51099496210 ≠ iter k 459895465889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2707: u = 27811 + 2707*131072 = 354839715, B = 204387675922, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 204387675922 = 1 ∧ iter 136 1839489083297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204387675922 ↔ P 1839489083297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 16222214. -/
theorem cell16_meet : iter 58 204387675922 = iter 58 1839489083297 := by
  decide +kernel
/-- Cell 17 at j = 2707: u = 224419 + 2707*262144 = 709848227, B = 408872578834, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 408872578834 = 1 ∧ iter 175 3679853209505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408872578834 ↔ P 3679853209505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 3530. -/
theorem cell17_meet : iter 152 408872578834 = iter 152 3679853209505 := by
  decide +kernel
/-- Cell 18 at j = 2707: u = 93347 + 2707*524288 = 1419340963, B = 817540394770, arrivals 138/222. -/
theorem cell18_arrivals :
    iter 138 817540394770 = 1 ∧ iter 222 7357863552929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817540394770 ↔ P 7357863552929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 817540394770 = iter 221 7357863552929 := by
  decide +kernel
/-- Cell 28 at j = 2707: u = 409824419 + 2707*452984832 = 1226639764643, B = 706544504434450, arrivals 311/311. -/
theorem cell28_arrivals :
    iter 311 706544504434450 = 1 ∧ iter 311 6358900539910049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706544504434450 ↔ P 6358900539910049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 141948218702. -/
theorem cell28_meet : iter 63 706544504434450 = iter 63 6358900539910049 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2707: [0, 1, 10, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3118546 ≠ iter k 28066913 ∧
    iter k 6237586 ≠ iter k 56138273 ∧
    iter k 3193401106 ≠ iter k 28740609953 ∧
    iter k 6387298066 ≠ iter k 57485682593 ∧
    iter k 12777451282 ≠ iter k 114997061537 ∧
    iter k 51099496210 ≠ iter k 459895465889 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2707
