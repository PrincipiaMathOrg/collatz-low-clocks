set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4118.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4118, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4118 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4118.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4118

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










/-- Cell 0 at j = 4118: u = 0 + 4118*2 = 8236, B = 4744018, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 4744018 = 1 ∧ iter 73 42696161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4744018 ↔ P 42696161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 361064. -/
theorem cell0_meet : iter 37 4744018 = iter 37 42696161 := by
  decide +kernel
/-- Cell 1 at j = 4118: u = 1 + 4118*4 = 16473, B = 9488530, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 9488530 = 1 ∧ iter 74 85396769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9488530 ↔ P 85396769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 949925. -/
theorem cell1_meet : iter 16 9488530 = iter 16 85396769 := by
  decide +kernel
/-- Cell 2 at j = 4118: u = 7 + 4118*8 = 32951, B = 18979858, arrivals 102/75. -/
theorem cell2_arrivals :
    iter 102 18979858 = 1 ∧ iter 75 170818721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18979858 ↔ P 170818721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18979858 ≠ iter k 170818721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4118: u = 11 + 4118*16 = 65899, B = 37957906, arrivals 76/214. -/
theorem cell3_arrivals :
    iter 76 37957906 = 1 ∧ iter 214 341621153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37957906 ↔ P 341621153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 37957906 = iter 213 341621153 := by
  decide +kernel
/-- Cell 4 at j = 4118: u = 19 + 4118*32 = 131795, B = 75914002, arrivals 104/177. -/
theorem cell4_arrivals :
    iter 104 75914002 = 1 ∧ iter 177 683226017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75914002 ↔ P 683226017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75914002 ≠ iter k 683226017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4118: u = 3 + 4118*64 = 263555, B = 151807762, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 151807762 = 1 ∧ iter 89 1366269857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151807762 ↔ P 1366269857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 4057355. -/
theorem cell5_meet : iter 29 151807762 = iter 29 1366269857 := by
  decide +kernel
/-- Cell 6 at j = 4118: u = 99 + 4118*128 = 527203, B = 303669010, arrivals 106/206. -/
theorem cell6_arrivals :
    iter 106 303669010 = 1 ∧ iter 206 2733021089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303669010 ↔ P 2733021089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 205, value 2. -/
theorem cell6_meet : iter 205 303669010 = iter 205 2733021089 := by
  decide +kernel
/-- Cell 7 at j = 4118: u = 35 + 4118*256 = 1054243, B = 607244050, arrivals 207/77. -/
theorem cell7_arrivals :
    iter 207 607244050 = 1 ∧ iter 77 5465196449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607244050 ↔ P 5465196449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 206, value 2. -/
theorem cell7_meet : iter 206 607244050 = iter 206 5465196449 := by
  decide +kernel
/-- Cell 8 at j = 4118: u = 419 + 4118*512 = 2108835, B = 1214689042, arrivals 208/208. -/
theorem cell8_arrivals :
    iter 208 1214689042 = 1 ∧ iter 208 10932201377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214689042 ↔ P 10932201377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 1343. -/
theorem cell8_meet : iter 145 1214689042 = iter 145 10932201377 := by
  decide +kernel
/-- Cell 9 at j = 4118: u = 675 + 4118*1024 = 4217507, B = 2429284114, arrivals 220/220. -/
theorem cell9_arrivals :
    iter 220 2429284114 = 1 ∧ iter 220 21863557025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2429284114 ↔ P 21863557025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 70, value 75049892. -/
theorem cell9_meet : iter 70 2429284114 = iter 70 21863557025 := by
  decide +kernel
/-- Cell 10 at j = 4118: u = 163 + 4118*2048 = 8433827, B = 4857884434, arrivals 183/148. -/
theorem cell10_arrivals :
    iter 183 4857884434 = 1 ∧ iter 148 43720959905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4857884434 ↔ P 43720959905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4857884434 ≠ iter k 43720959905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4118: u = 1187 + 4118*4096 = 16868515, B = 9716264722, arrivals 184/211. -/
theorem cell11_arrivals :
    iter 184 9716264722 = 1 ∧ iter 211 87446382497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9716264722 ↔ P 87446382497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9716264722 ≠ iter k 87446382497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4118: u = 7331 + 4118*8192 = 33741987, B = 19435384594, arrivals 204/120. -/
theorem cell12_arrivals :
    iter 204 19435384594 = 1 ∧ iter 120 174918461345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19435384594 ↔ P 174918461345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 19435384594 = iter 203 174918461345 := by
  decide +kernel
/-- Cell 13 at j = 4118: u = 3235 + 4118*16384 = 67472547, B = 38864187154, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 38864187154 = 1 ∧ iter 186 349777684385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38864187154 ↔ P 349777684385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 116987960. -/
theorem cell13_meet : iter 48 38864187154 = iter 48 349777684385 := by
  decide +kernel
/-- Cell 14 at j = 4118: u = 11427 + 4118*32768 = 134950051, B = 77731229458, arrivals 130/152. -/
theorem cell14_arrivals :
    iter 130 77731229458 = 1 ∧ iter 152 699581065121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77731229458 ↔ P 699581065121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 77731229458 = iter 151 699581065121 := by
  decide +kernel
/-- Cell 16 at j = 4118: u = 27811 + 4118*131072 = 539782307, B = 310914608914, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 310914608914 = 1 ∧ iter 189 2798231480225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310914608914 ↔ P 2798231480225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 23108816. -/
theorem cell16_meet : iter 47 310914608914 = iter 47 2798231480225 := by
  decide +kernel
/-- Cell 17 at j = 4118: u = 224419 + 4118*262144 = 1079733411, B = 621926444818, arrivals 274/155. -/
theorem cell17_arrivals :
    iter 274 621926444818 = 1 ∧ iter 155 5597338003361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621926444818 ↔ P 5597338003361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 621926444818 ≠ iter k 5597338003361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4118: u = 93347 + 4118*524288 = 2159111331, B = 1243648126738, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1243648126738 = 1 ∧ iter 156 11192833140641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243648126738 ↔ P 11192833140641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 438207977. -/
theorem cell18_meet : iter 40 1243648126738 = iter 40 11192833140641 := by
  decide +kernel
/-- Cell 28 at j = 4118: u = 409824419 + 4118*452984832 = 1865801362595, B = 1074701584854802, arrivals 291/291. -/
theorem cell28_arrivals :
    iter 291 1074701584854802 = 1 ∧ iter 291 9672314263693217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074701584854802 ↔ P 9672314263693217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 118, value 1692542. -/
theorem cell28_meet : iter 118 1074701584854802 = iter 118 9672314263693217 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4118: [2, 4, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18979858 ≠ iter k 170818721 ∧
    iter k 75914002 ≠ iter k 683226017 ∧
    iter k 4857884434 ≠ iter k 43720959905 ∧
    iter k 9716264722 ≠ iter k 87446382497 ∧
    iter k 621926444818 ≠ iter k 5597338003361 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4118
