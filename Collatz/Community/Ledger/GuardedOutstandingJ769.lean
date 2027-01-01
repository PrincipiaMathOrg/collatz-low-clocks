set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 769.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 769, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 769 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 769.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ769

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










/-- Cell 0 at j = 769: u = 0 + 769*2 = 1538, B = 885970, arrivals 66/142. -/
theorem cell0_arrivals :
    iter 66 885970 = 1 ∧ iter 142 7973729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885970 ↔ P 7973729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 885970 = iter 141 7973729 := by
  decide +kernel
/-- Cell 1 at j = 769: u = 1 + 769*4 = 3077, B = 1772434, arrivals 67/97. -/
theorem cell1_arrivals :
    iter 67 1772434 = 1 ∧ iter 97 15951905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1772434 ↔ P 15951905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 1772434 = iter 96 15951905 := by
  decide +kernel
/-- Cell 2 at j = 769: u = 7 + 769*8 = 6159, B = 3547666, arrivals 82/82. -/
theorem cell2_arrivals :
    iter 82 3547666 = 1 ∧ iter 82 31928993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3547666 ↔ P 31928993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 452. -/
theorem cell2_meet : iter 70 3547666 = iter 70 31928993 := by
  decide +kernel
/-- Cell 3 at j = 769: u = 11 + 769*16 = 12315, B = 7093522, arrivals 83/83. -/
theorem cell3_arrivals :
    iter 83 7093522 = 1 ∧ iter 83 63841697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7093522 ↔ P 63841697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 24023. -/
theorem cell3_meet : iter 51 7093522 = iter 51 63841697 := by
  decide +kernel
/-- Cell 4 at j = 769: u = 19 + 769*32 = 24627, B = 14185234, arrivals 62/84. -/
theorem cell4_arrivals :
    iter 62 14185234 = 1 ∧ iter 84 127667105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14185234 ↔ P 127667105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 2. -/
theorem cell4_meet : iter 83 14185234 = iter 83 127667105 := by
  decide +kernel
/-- Cell 5 at j = 769: u = 3 + 769*64 = 49219, B = 28350226, arrivals 212/147. -/
theorem cell5_arrivals :
    iter 212 28350226 = 1 ∧ iter 147 255152033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28350226 ↔ P 255152033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28350226 ≠ iter k 255152033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 769: u = 99 + 769*128 = 98531, B = 56753938, arrivals 167/86. -/
theorem cell6_arrivals :
    iter 167 56753938 = 1 ∧ iter 86 510785441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56753938 ↔ P 510785441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 56753938 ≠ iter k 510785441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 769: u = 35 + 769*256 = 196899, B = 113413906, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 113413906 = 1 ∧ iter 157 1020725153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113413906 ↔ P 1020725153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 17031296. -/
theorem cell7_meet : iter 17 113413906 = iter 17 1020725153 := by
  decide +kernel
/-- Cell 8 at j = 769: u = 419 + 769*512 = 394147, B = 227028754, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 227028754 = 1 ∧ iter 104 2043258785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227028754 ↔ P 2043258785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 64722989. -/
theorem cell8_meet : iter 24 227028754 = iter 24 2043258785 := by
  decide +kernel
/-- Cell 9 at j = 769: u = 675 + 769*1024 = 788131, B = 453963538, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 453963538 = 1 ∧ iter 170 4085671841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453963538 ↔ P 4085671841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 43139729. -/
theorem cell9_meet : iter 24 453963538 = iter 24 4085671841 := by
  decide +kernel
/-- Cell 10 at j = 769: u = 163 + 769*2048 = 1575075, B = 907243282, arrivals 198/95. -/
theorem cell10_arrivals :
    iter 198 907243282 = 1 ∧ iter 95 8165189537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907243282 ↔ P 8165189537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 907243282 ≠ iter k 8165189537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 769: u = 1187 + 769*4096 = 3151011, B = 1814982418, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 1814982418 = 1 ∧ iter 115 16334841761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1814982418 ↔ P 16334841761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 92091107. -/
theorem cell11_meet : iter 36 1814982418 = iter 36 16334841761 := by
  decide +kernel
/-- Cell 12 at j = 769: u = 7331 + 769*8192 = 6306979, B = 3632819986, arrivals 162/124. -/
theorem cell12_arrivals :
    iter 162 3632819986 = 1 ∧ iter 124 32695379873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3632819986 ↔ P 32695379873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 3632819986 = iter 161 32695379873 := by
  decide +kernel
/-- Cell 13 at j = 769: u = 3235 + 769*16384 = 12602531, B = 7259057938, arrivals 177/182. -/
theorem cell13_arrivals :
    iter 177 7259057938 = 1 ∧ iter 182 65331521441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7259057938 ↔ P 65331521441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7259057938 ≠ iter k 65331521441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 769: u = 11427 + 769*32768 = 25210019, B = 14520971026, arrivals 183/221. -/
theorem cell14_arrivals :
    iter 183 14520971026 = 1 ∧ iter 221 130688739233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14520971026 ↔ P 130688739233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 220, value 2. -/
theorem cell14_meet : iter 220 14520971026 = iter 220 130688739233 := by
  decide +kernel
/-- Cell 16 at j = 769: u = 27811 + 769*131072 = 100822179, B = 58073575186, arrivals 177/128. -/
theorem cell16_arrivals :
    iter 177 58073575186 = 1 ∧ iter 128 522662176673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58073575186 ↔ P 522662176673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 58073575186 ≠ iter k 522662176673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 769: u = 224419 + 769*262144 = 201813155, B = 116244377362, arrivals 129/113. -/
theorem cell17_arrivals :
    iter 129 116244377362 = 1 ∧ iter 113 1046199396257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116244377362 ↔ P 1046199396257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 2. -/
theorem cell17_meet : iter 128 116244377362 = iter 128 1046199396257 := by
  decide +kernel
/-- Cell 18 at j = 769: u = 93347 + 769*524288 = 403270819, B = 232283991826, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 232283991826 = 1 ∧ iter 182 2090555926433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232283991826 ↔ P 2090555926433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 149502962. -/
theorem cell18_meet : iter 74 232283991826 = iter 74 2090555926433 := by
  decide +kernel
/-- Cell 28 at j = 769: u = 409824419 + 769*452984832 = 348755160227, B = 200882972290834, arrivals 238/187. -/
theorem cell28_arrivals :
    iter 238 200882972290834 = 1 ∧ iter 187 1807946750617505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200882972290834 ↔ P 1807946750617505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 200882972290834 ≠ iter k 1807946750617505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 769: [5, 6, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28350226 ≠ iter k 255152033 ∧
    iter k 56753938 ≠ iter k 510785441 ∧
    iter k 907243282 ≠ iter k 8165189537 ∧
    iter k 7259057938 ≠ iter k 65331521441 ∧
    iter k 58073575186 ≠ iter k 522662176673 ∧
    iter k 200882972290834 ≠ iter k 1807946750617505 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ769
