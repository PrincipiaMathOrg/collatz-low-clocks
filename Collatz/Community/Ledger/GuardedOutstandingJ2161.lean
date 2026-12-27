set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2161.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2161, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2161 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2161.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2161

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










/-- Cell 0 at j = 2161: u = 0 + 2161*2 = 4322, B = 2489554, arrivals 91/69. -/
theorem cell0_arrivals :
    iter 91 2489554 = 1 ∧ iter 69 22405985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2489554 ↔ P 22405985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 2. -/
theorem cell0_meet : iter 90 2489554 = iter 90 22405985 := by
  decide +kernel
/-- Cell 1 at j = 2161: u = 1 + 2161*4 = 8645, B = 4979602, arrivals 116/59. -/
theorem cell1_arrivals :
    iter 116 4979602 = 1 ∧ iter 59 44816417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4979602 ↔ P 44816417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4979602 ≠ iter k 44816417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2161: u = 7 + 2161*8 = 17295, B = 9962002, arrivals 71/182. -/
theorem cell2_arrivals :
    iter 71 9962002 = 1 ∧ iter 182 89658017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9962002 ↔ P 89658017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9962002 ≠ iter k 89658017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2161: u = 11 + 2161*16 = 34587, B = 19922194, arrivals 61/110. -/
theorem cell3_arrivals :
    iter 61 19922194 = 1 ∧ iter 110 179299745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19922194 ↔ P 179299745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19922194 ≠ iter k 179299745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2161: u = 19 + 2161*32 = 69171, B = 39842578, arrivals 184/165. -/
theorem cell4_arrivals :
    iter 184 39842578 = 1 ∧ iter 165 358583201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39842578 ↔ P 358583201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39842578 ≠ iter k 358583201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2161: u = 3 + 2161*64 = 138307, B = 79664914, arrivals 166/120. -/
theorem cell5_arrivals :
    iter 166 79664914 = 1 ∧ iter 120 716984225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79664914 ↔ P 716984225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 79664914 = iter 165 716984225 := by
  decide +kernel
/-- Cell 6 at j = 2161: u = 99 + 2161*128 = 276707, B = 159383314, arrivals 64/205. -/
theorem cell6_arrivals :
    iter 64 159383314 = 1 ∧ iter 205 1434449825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159383314 ↔ P 1434449825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 159383314 ≠ iter k 1434449825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2161: u = 35 + 2161*256 = 553251, B = 318672658, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 318672658 = 1 ∧ iter 114 2868053921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318672658 ↔ P 2868053921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 47854874. -/
theorem cell7_meet : iter 17 318672658 = iter 17 2868053921 := by
  decide +kernel
/-- Cell 8 at j = 2161: u = 419 + 2161*512 = 1106851, B = 637546258, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 637546258 = 1 ∧ iter 115 5737916321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637546258 ↔ P 5737916321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 53853707. -/
theorem cell8_meet : iter 21 637546258 = iter 21 5737916321 := by
  decide +kernel
/-- Cell 9 at j = 2161: u = 675 + 2161*1024 = 2213539, B = 1274998546, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1274998546 = 1 ∧ iter 100 11474986913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1274998546 ↔ P 11474986913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 53849738. -/
theorem cell9_meet : iter 22 1274998546 = iter 22 11474986913 := by
  decide +kernel
/-- Cell 10 at j = 2161: u = 163 + 2161*2048 = 4425891, B = 2549313298, arrivals 125/185. -/
theorem cell10_arrivals :
    iter 125 2549313298 = 1 ∧ iter 185 22943819681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2549313298 ↔ P 22943819681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 2549313298 = iter 184 22943819681 := by
  decide +kernel
/-- Cell 11 at j = 2161: u = 1187 + 2161*4096 = 8852643, B = 5099122450, arrivals 229/229. -/
theorem cell11_arrivals :
    iter 229 5099122450 = 1 ∧ iter 229 45892102049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5099122450 ↔ P 45892102049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 14018609. -/
theorem cell11_meet : iter 83 5099122450 = iter 83 45892102049 := by
  decide +kernel
/-- Cell 12 at j = 2161: u = 7331 + 2161*8192 = 17710243, B = 10201100050, arrivals 211/276. -/
theorem cell12_arrivals :
    iter 211 10201100050 = 1 ∧ iter 276 91809900449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10201100050 ↔ P 91809900449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10201100050 ≠ iter k 91809900449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2161: u = 3235 + 2161*16384 = 35409059, B = 20395618066, arrivals 128/250. -/
theorem cell13_arrivals :
    iter 128 20395618066 = 1 ∧ iter 250 183560562593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20395618066 ↔ P 183560562593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 20395618066 = iter 249 183560562593 := by
  decide +kernel
/-- Cell 14 at j = 2161: u = 11427 + 2161*32768 = 70823075, B = 40794091282, arrivals 232/232. -/
theorem cell14_arrivals :
    iter 232 40794091282 = 1 ∧ iter 232 367146821537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40794091282 ↔ P 367146821537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 1398738071. -/
theorem cell14_meet : iter 54 40794091282 = iter 54 367146821537 := by
  decide +kernel
/-- Cell 16 at j = 2161: u = 27811 + 2161*131072 = 283274403, B = 163166056210, arrivals 191/123. -/
theorem cell16_arrivals :
    iter 191 163166056210 = 1 ∧ iter 123 1468494505889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163166056210 ↔ P 1468494505889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 163166056210 = iter 190 1468494505889 := by
  decide +kernel
/-- Cell 17 at j = 2161: u = 224419 + 2161*262144 = 566717603, B = 326429339410, arrivals 124/124. -/
theorem cell17_arrivals :
    iter 124 326429339410 = 1 ∧ iter 124 2937864054689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326429339410 ↔ P 2937864054689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 6065489. -/
theorem cell17_meet : iter 49 326429339410 = iter 49 2937864054689 := by
  decide +kernel
/-- Cell 18 at j = 2161: u = 93347 + 2161*524288 = 1133079715, B = 652653915922, arrivals 293/133. -/
theorem cell18_arrivals :
    iter 293 652653915922 = 1 ∧ iter 133 5873885243297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652653915922 ↔ P 5873885243297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 292, value 2. -/
theorem cell18_meet : iter 292 652653915922 = iter 292 5873885243297 := by
  decide +kernel
/-- Cell 28 at j = 2161: u = 409824419 + 2161*452984832 = 979310046371, B = 564082586709778, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 564082586709778 = 1 ∧ iter 214 5076743280388001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564082586709778 ↔ P 5076743280388001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 88337058446. -/
theorem cell28_meet : iter 38 564082586709778 = iter 38 5076743280388001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2161: [1, 2, 3, 4, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4979602 ≠ iter k 44816417 ∧
    iter k 9962002 ≠ iter k 89658017 ∧
    iter k 19922194 ≠ iter k 179299745 ∧
    iter k 39842578 ≠ iter k 358583201 ∧
    iter k 159383314 ≠ iter k 1434449825 ∧
    iter k 10201100050 ≠ iter k 91809900449 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2161
