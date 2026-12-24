set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1344.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1344, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1344 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1344.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1344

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










/-- Cell 0 at j = 1344: u = 0 + 1344*2 = 2688, B = 1548370, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 1548370 = 1 ∧ iter 127 13935329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1548370 ↔ P 13935329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 331067. -/
theorem cell0_meet : iter 26 1548370 = iter 26 13935329 := by
  decide +kernel
/-- Cell 1 at j = 1344: u = 1 + 1344*4 = 5377, B = 3097234, arrivals 90/166. -/
theorem cell1_arrivals :
    iter 90 3097234 = 1 ∧ iter 166 27875105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3097234 ↔ P 27875105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 3097234 = iter 165 27875105 := by
  decide +kernel
/-- Cell 2 at j = 1344: u = 7 + 1344*8 = 10759, B = 6197266, arrivals 72/110. -/
theorem cell2_arrivals :
    iter 72 6197266 = 1 ∧ iter 110 55775393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6197266 ↔ P 55775393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 6197266 = iter 109 55775393 := by
  decide +kernel
/-- Cell 3 at j = 1344: u = 11 + 1344*16 = 21515, B = 12392722, arrivals 176/130. -/
theorem cell3_arrivals :
    iter 176 12392722 = 1 ∧ iter 130 111534497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12392722 ↔ P 111534497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 12392722 = iter 175 111534497 := by
  decide +kernel
/-- Cell 4 at j = 1344: u = 19 + 1344*32 = 43027, B = 24783634, arrivals 169/123. -/
theorem cell4_arrivals :
    iter 169 24783634 = 1 ∧ iter 123 223052705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24783634 ↔ P 223052705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 24783634 = iter 168 223052705 := by
  decide +kernel
/-- Cell 5 at j = 1344: u = 3 + 1344*64 = 86019, B = 49547026, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 49547026 = 1 ∧ iter 170 445923233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49547026 ↔ P 445923233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 5580335. -/
theorem cell5_meet : iter 19 49547026 = iter 19 445923233 := by
  decide +kernel
/-- Cell 6 at j = 1344: u = 99 + 1344*128 = 172131, B = 99147538, arrivals 95/217. -/
theorem cell6_arrivals :
    iter 95 99147538 = 1 ∧ iter 217 892327841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99147538 ↔ P 892327841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 99147538 = iter 216 892327841 := by
  decide +kernel
/-- Cell 7 at j = 1344: u = 35 + 1344*256 = 344099, B = 198201106, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 198201106 = 1 ∧ iter 118 1783809953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198201106 ↔ P 1783809953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19842491. -/
theorem cell7_meet : iter 16 198201106 = iter 16 1783809953 := by
  decide +kernel
/-- Cell 8 at j = 1344: u = 419 + 1344*512 = 688547, B = 396603154, arrivals 78/78. -/
theorem cell8_arrivals :
    iter 78 396603154 = 1 ∧ iter 78 3569428385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396603154 ↔ P 3569428385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 29778824. -/
theorem cell8_meet : iter 18 396603154 = iter 18 3569428385 := by
  decide +kernel
/-- Cell 9 at j = 1344: u = 675 + 1344*1024 = 1376931, B = 793112338, arrivals 136/166. -/
theorem cell9_arrivals :
    iter 136 793112338 = 1 ∧ iter 166 7138011041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793112338 ↔ P 7138011041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 793112338 = iter 165 7138011041 := by
  decide +kernel
/-- Cell 10 at j = 1344: u = 163 + 1344*2048 = 2752675, B = 1585540882, arrivals 110/202. -/
theorem cell10_arrivals :
    iter 110 1585540882 = 1 ∧ iter 202 14269867937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1585540882 ↔ P 14269867937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 1585540882 = iter 201 14269867937 := by
  decide +kernel
/-- Cell 11 at j = 1344: u = 1187 + 1344*4096 = 5506211, B = 3171577618, arrivals 119/122. -/
theorem cell11_arrivals :
    iter 119 3171577618 = 1 ∧ iter 122 28544198561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3171577618 ↔ P 28544198561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3171577618 ≠ iter k 28544198561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1344: u = 7331 + 1344*8192 = 11017379, B = 6346010386, arrivals 120/120. -/
theorem cell12_arrivals :
    iter 120 6346010386 = 1 ∧ iter 120 57114093473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6346010386 ↔ P 57114093473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 98, value 533. -/
theorem cell12_meet : iter 98 6346010386 = iter 98 57114093473 := by
  decide +kernel
/-- Cell 13 at j = 1344: u = 3235 + 1344*16384 = 22023331, B = 12685438738, arrivals 197/124. -/
theorem cell13_arrivals :
    iter 197 12685438738 = 1 ∧ iter 124 114168948641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12685438738 ↔ P 114168948641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12685438738 ≠ iter k 114168948641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1344: u = 11427 + 1344*32768 = 44051619, B = 25373732626, arrivals 103/179. -/
theorem cell14_arrivals :
    iter 103 25373732626 = 1 ∧ iter 179 228363593633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25373732626 ↔ P 228363593633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 25373732626 = iter 178 228363593633 := by
  decide +kernel
/-- Cell 16 at j = 1344: u = 27811 + 1344*131072 = 176188579, B = 101484621586, arrivals 105/208. -/
theorem cell16_arrivals :
    iter 105 101484621586 = 1 ∧ iter 208 913361594273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101484621586 ↔ P 913361594273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 101484621586 ≠ iter k 913361594273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1344: u = 224419 + 1344*262144 = 352545955, B = 203066470162, arrivals 190/106. -/
theorem cell17_arrivals :
    iter 190 203066470162 = 1 ∧ iter 106 1827598231457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203066470162 ↔ P 1827598231457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 203066470162 = iter 189 1827598231457 := by
  decide +kernel
/-- Cell 18 at j = 1344: u = 93347 + 1344*524288 = 704736419, B = 405928177426, arrivals 164/191. -/
theorem cell18_arrivals :
    iter 164 405928177426 = 1 ∧ iter 191 3653353596833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405928177426 ↔ P 3653353596833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 405928177426 ≠ iter k 3653353596833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1344: u = 409824419 + 1344*452984832 = 609221438627, B = 350911548649234, arrivals 131/131. -/
theorem cell28_arrivals :
    iter 131 350911548649234 = 1 ∧ iter 131 3158203937843105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350911548649234 ↔ P 3158203937843105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 580245536. -/
theorem cell28_meet : iter 62 350911548649234 = iter 62 3158203937843105 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1344: [11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3171577618 ≠ iter k 28544198561 ∧
    iter k 12685438738 ≠ iter k 114168948641 ∧
    iter k 101484621586 ≠ iter k 913361594273 ∧
    iter k 405928177426 ≠ iter k 3653353596833 :=
  ⟨cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1344
