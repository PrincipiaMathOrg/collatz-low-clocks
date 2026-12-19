set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 331.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 331, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 331 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 331.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ331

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










/-- Cell 0 at j = 331: u = 0 + 331*2 = 662, B = 381394, arrivals 71/163. -/
theorem cell0_arrivals :
    iter 71 381394 = 1 ∧ iter 163 3432545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381394 ↔ P 3432545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 381394 = iter 162 3432545 := by
  decide +kernel
/-- Cell 1 at j = 331: u = 1 + 331*4 = 1325, B = 763282, arrivals 99/88. -/
theorem cell1_arrivals :
    iter 99 763282 = 1 ∧ iter 88 6869537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763282 ↔ P 6869537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 763282 ≠ iter k 6869537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 331: u = 7 + 331*8 = 2655, B = 1529362, arrivals 127/92. -/
theorem cell2_arrivals :
    iter 127 1529362 = 1 ∧ iter 92 13764257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1529362 ↔ P 13764257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1529362 ≠ iter k 13764257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 331: u = 11 + 331*16 = 5307, B = 3056914, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 3056914 = 1 ∧ iter 147 27512225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3056914 ↔ P 27512225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 20. -/
theorem cell3_meet : iter 141 3056914 = iter 141 27512225 := by
  decide +kernel
/-- Cell 4 at j = 331: u = 19 + 331*32 = 10611, B = 6112018, arrivals 129/186. -/
theorem cell4_arrivals :
    iter 129 6112018 = 1 ∧ iter 186 55008161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6112018 ↔ P 55008161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6112018 ≠ iter k 55008161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 331: u = 3 + 331*64 = 21187, B = 12203794, arrivals 130/168. -/
theorem cell5_arrivals :
    iter 130 12203794 = 1 ∧ iter 168 109834145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12203794 ↔ P 109834145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 12203794 = iter 167 109834145 := by
  decide +kernel
/-- Cell 6 at j = 331: u = 99 + 331*128 = 42467, B = 24461074, arrivals 150/131. -/
theorem cell6_arrivals :
    iter 150 24461074 = 1 ∧ iter 131 220149665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24461074 ↔ P 220149665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 24461074 ≠ iter k 220149665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 331: u = 35 + 331*256 = 84771, B = 48828178, arrivals 170/151. -/
theorem cell7_arrivals :
    iter 170 48828178 = 1 ∧ iter 151 439453601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48828178 ↔ P 439453601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 48828178 ≠ iter k 439453601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 331: u = 419 + 331*512 = 169891, B = 97857298, arrivals 63/133. -/
theorem cell8_arrivals :
    iter 63 97857298 = 1 ∧ iter 133 880715681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97857298 ↔ P 880715681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 97857298 = iter 132 880715681 := by
  decide +kernel
/-- Cell 9 at j = 331: u = 675 + 331*1024 = 339619, B = 195620626, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 195620626 = 1 ∧ iter 153 1760585633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195620626 ↔ P 1760585633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 774569. -/
theorem cell9_meet : iter 27 195620626 = iter 27 1760585633 := by
  decide +kernel
/-- Cell 10 at j = 331: u = 163 + 331*2048 = 678051, B = 390557458, arrivals 135/97. -/
theorem cell10_arrivals :
    iter 135 390557458 = 1 ∧ iter 97 3515017121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390557458 ↔ P 3515017121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 390557458 = iter 134 3515017121 := by
  decide +kernel
/-- Cell 11 at j = 331: u = 1187 + 331*4096 = 1356963, B = 781610770, arrivals 117/174. -/
theorem cell11_arrivals :
    iter 117 781610770 = 1 ∧ iter 174 7034496929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781610770 ↔ P 7034496929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 781610770 ≠ iter k 7034496929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 331: u = 7331 + 331*8192 = 2718883, B = 1566076690, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 1566076690 = 1 ∧ iter 156 14094690209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1566076690 ↔ P 14094690209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 34, value 11772116. -/
theorem cell12_meet : iter 34 1566076690 = iter 34 14094690209 := by
  decide +kernel
/-- Cell 13 at j = 331: u = 3235 + 331*16384 = 5426339, B = 3125571346, arrivals 149/195. -/
theorem cell13_arrivals :
    iter 149 3125571346 = 1 ∧ iter 195 28130142113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3125571346 ↔ P 28130142113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 3125571346 = iter 194 28130142113 := by
  decide +kernel
/-- Cell 14 at j = 331: u = 11427 + 331*32768 = 10857635, B = 6253997842, arrivals 139/242. -/
theorem cell14_arrivals :
    iter 139 6253997842 = 1 ∧ iter 242 56285980577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6253997842 ↔ P 56285980577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6253997842 ≠ iter k 56285980577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 331: u = 27811 + 331*131072 = 43412643, B = 25005682450, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 25005682450 = 1 ∧ iter 168 225051142049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25005682450 ↔ P 225051142049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 179030. -/
theorem cell16_meet : iter 90 25005682450 = iter 90 225051142049 := by
  decide +kernel
/-- Cell 17 at j = 331: u = 224419 + 331*262144 = 86994083, B = 50108591890, arrivals 180/218. -/
theorem cell17_arrivals :
    iter 180 50108591890 = 1 ∧ iter 218 450977327009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50108591890 ↔ P 450977327009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 50108591890 = iter 217 450977327009 := by
  decide +kernel
/-- Cell 18 at j = 331: u = 93347 + 331*524288 = 173632675, B = 100012420882, arrivals 200/227. -/
theorem cell18_arrivals :
    iter 200 100012420882 = 1 ∧ iter 227 900111787937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100012420882 ↔ P 900111787937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 100012420882 ≠ iter k 900111787937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 331: u = 409824419 + 331*452984832 = 150347803811, B = 86600334995218, arrivals 175/148. -/
theorem cell28_arrivals :
    iter 175 86600334995218 = 1 ∧ iter 148 779403014956961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86600334995218 ↔ P 779403014956961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 86600334995218 ≠ iter k 779403014956961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 331: [1, 2, 4, 6, 7, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 763282 ≠ iter k 6869537 ∧
    iter k 1529362 ≠ iter k 13764257 ∧
    iter k 6112018 ≠ iter k 55008161 ∧
    iter k 24461074 ≠ iter k 220149665 ∧
    iter k 48828178 ≠ iter k 439453601 ∧
    iter k 781610770 ≠ iter k 7034496929 ∧
    iter k 6253997842 ≠ iter k 56285980577 ∧
    iter k 100012420882 ≠ iter k 900111787937 ∧
    iter k 86600334995218 ≠ iter k 779403014956961 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ331
