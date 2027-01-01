set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2295.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2295, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2295 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2295.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2295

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










/-- Cell 0 at j = 2295: u = 0 + 2295*2 = 4590, B = 2643922, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 2643922 = 1 ∧ iter 85 23795297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2643922 ↔ P 23795297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 62813. -/
theorem cell0_meet : iter 26 2643922 = iter 26 23795297 := by
  decide +kernel
/-- Cell 1 at j = 2295: u = 1 + 2295*4 = 9181, B = 5288338, arrivals 124/170. -/
theorem cell1_arrivals :
    iter 124 5288338 = 1 ∧ iter 170 47595041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5288338 ↔ P 47595041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5288338 = iter 169 47595041 := by
  decide +kernel
/-- Cell 2 at j = 2295: u = 7 + 2295*8 = 18367, B = 10579474, arrivals 114/144. -/
theorem cell2_arrivals :
    iter 114 10579474 = 1 ∧ iter 144 95215265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10579474 ↔ P 95215265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10579474 = iter 143 95215265 := by
  decide +kernel
/-- Cell 3 at j = 2295: u = 11 + 2295*16 = 36731, B = 21157138, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 21157138 = 1 ∧ iter 145 190414241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21157138 ↔ P 190414241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 119279. -/
theorem cell3_meet : iter 36 21157138 = iter 36 190414241 := by
  decide +kernel
/-- Cell 4 at j = 2295: u = 19 + 2295*32 = 73459, B = 42312466, arrivals 146/89. -/
theorem cell4_arrivals :
    iter 146 42312466 = 1 ∧ iter 89 380812193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42312466 ↔ P 380812193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42312466 ≠ iter k 380812193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2295: u = 3 + 2295*64 = 146883, B = 84604690, arrivals 185/147. -/
theorem cell5_arrivals :
    iter 185 84604690 = 1 ∧ iter 147 761442209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84604690 ↔ P 761442209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 184, value 2. -/
theorem cell5_meet : iter 184 84604690 = iter 184 761442209 := by
  decide +kernel
/-- Cell 6 at j = 2295: u = 99 + 2295*128 = 293859, B = 169262866, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 169262866 = 1 ∧ iter 118 1523365793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169262866 ↔ P 1523365793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 1207730. -/
theorem cell6_meet : iter 42 169262866 = iter 42 1523365793 := by
  decide +kernel
/-- Cell 7 at j = 2295: u = 35 + 2295*256 = 587555, B = 338431762, arrivals 149/233. -/
theorem cell7_arrivals :
    iter 149 338431762 = 1 ∧ iter 233 3045885857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338431762 ↔ P 3045885857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 232, value 2. -/
theorem cell7_meet : iter 232 338431762 = iter 232 3045885857 := by
  decide +kernel
/-- Cell 8 at j = 2295: u = 419 + 2295*512 = 1175459, B = 677064466, arrivals 150/123. -/
theorem cell8_arrivals :
    iter 150 677064466 = 1 ∧ iter 123 6093580193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677064466 ↔ P 6093580193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 677064466 ≠ iter k 6093580193 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2295: u = 675 + 2295*1024 = 2350755, B = 1354034962, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1354034962 = 1 ∧ iter 151 12186314657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1354034962 ↔ P 12186314657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 21445445. -/
theorem cell9_meet : iter 25 1354034962 = iter 25 12186314657 := by
  decide +kernel
/-- Cell 10 at j = 2295: u = 163 + 2295*2048 = 4700323, B = 2707386130, arrivals 95/152. -/
theorem cell10_arrivals :
    iter 95 2707386130 = 1 ∧ iter 152 24366475169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2707386130 ↔ P 24366475169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2707386130 ≠ iter k 24366475169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2295: u = 1187 + 2295*4096 = 9401507, B = 5415268114, arrivals 180/153. -/
theorem cell11_arrivals :
    iter 180 5415268114 = 1 ∧ iter 153 48737413025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5415268114 ↔ P 48737413025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5415268114 ≠ iter k 48737413025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2295: u = 7331 + 2295*8192 = 18807971, B = 10833391378, arrivals 124/127. -/
theorem cell12_arrivals :
    iter 124 10833391378 = 1 ∧ iter 127 97500522401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10833391378 ↔ P 97500522401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10833391378 ≠ iter k 97500522401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2295: u = 3235 + 2295*16384 = 37604515, B = 21660200722, arrivals 144/201. -/
theorem cell13_arrivals :
    iter 144 21660200722 = 1 ∧ iter 201 194941806497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21660200722 ↔ P 194941806497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21660200722 ≠ iter k 194941806497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2295: u = 11427 + 2295*32768 = 75213987, B = 43323256594, arrivals 194/148. -/
theorem cell14_arrivals :
    iter 194 43323256594 = 1 ∧ iter 148 389909309345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43323256594 ↔ P 389909309345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 43323256594 = iter 193 389909309345 := by
  decide +kernel
/-- Cell 16 at j = 2295: u = 27811 + 2295*131072 = 300838051, B = 173282717458, arrivals 131/147. -/
theorem cell16_arrivals :
    iter 131 173282717458 = 1 ∧ iter 147 1559544457121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173282717458 ↔ P 1559544457121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 173282717458 = iter 146 1559544457121 := by
  decide +kernel
/-- Cell 17 at j = 2295: u = 224419 + 2295*262144 = 601844899, B = 346662661906, arrivals 132/205. -/
theorem cell17_arrivals :
    iter 132 346662661906 = 1 ∧ iter 205 3119963957153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346662661906 ↔ P 3119963957153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 346662661906 ≠ iter k 3119963957153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2295: u = 93347 + 2295*524288 = 1203334307, B = 693120560914, arrivals 133/206. -/
theorem cell18_arrivals :
    iter 133 693120560914 = 1 ∧ iter 206 6238085048225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693120560914 ↔ P 6238085048225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 693120560914 ≠ iter k 6238085048225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2295: u = 409824419 + 2295*452984832 = 1040010013859, B = 599045767982866, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 599045767982866 = 1 ∧ iter 211 5391411911845793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599045767982866 ↔ P 5391411911845793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 2347958198. -/
theorem cell28_meet : iter 56 599045767982866 = iter 56 5391411911845793 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2295: [4, 8, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 42312466 ≠ iter k 380812193 ∧
    iter k 677064466 ≠ iter k 6093580193 ∧
    iter k 2707386130 ≠ iter k 24366475169 ∧
    iter k 5415268114 ≠ iter k 48737413025 ∧
    iter k 10833391378 ≠ iter k 97500522401 ∧
    iter k 21660200722 ≠ iter k 194941806497 ∧
    iter k 346662661906 ≠ iter k 3119963957153 ∧
    iter k 693120560914 ≠ iter k 6238085048225 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2295
