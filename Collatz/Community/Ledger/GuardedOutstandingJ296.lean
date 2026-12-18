set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 296.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 296, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 296 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 296.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ296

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










/-- Cell 0 at j = 296: u = 0 + 296*2 = 592, B = 341074, arrivals 147/109. -/
theorem cell0_arrivals :
    iter 147 341074 = 1 ∧ iter 109 3069665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341074 ↔ P 3069665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 341074 = iter 146 3069665 := by
  decide +kernel
/-- Cell 1 at j = 296: u = 1 + 296*4 = 1185, B = 682642, arrivals 129/148. -/
theorem cell1_arrivals :
    iter 129 682642 = 1 ∧ iter 148 6143777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682642 ↔ P 6143777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 682642 ≠ iter k 6143777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 296: u = 7 + 296*8 = 2375, B = 1368082, arrivals 73/141. -/
theorem cell2_arrivals :
    iter 73 1368082 = 1 ∧ iter 141 12312737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1368082 ↔ P 12312737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 1368082 = iter 140 12312737 := by
  decide +kernel
/-- Cell 3 at j = 296: u = 11 + 296*16 = 4747, B = 2734354, arrivals 74/142. -/
theorem cell3_arrivals :
    iter 74 2734354 = 1 ∧ iter 142 24609185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2734354 ↔ P 24609185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 2734354 = iter 141 24609185 := by
  decide +kernel
/-- Cell 4 at j = 296: u = 19 + 296*32 = 9491, B = 5466898, arrivals 143/143. -/
theorem cell4_arrivals :
    iter 143 5466898 = 1 ∧ iter 143 49202081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5466898 ↔ P 49202081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 519515. -/
theorem cell4_meet : iter 24 5466898 = iter 24 49202081 := by
  decide +kernel
/-- Cell 5 at j = 296: u = 3 + 296*64 = 18947, B = 10913554, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 10913554 = 1 ∧ iter 133 98221985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10913554 ↔ P 98221985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 20. -/
theorem cell5_meet : iter 127 10913554 = iter 127 98221985 := by
  decide +kernel
/-- Cell 6 at j = 296: u = 99 + 296*128 = 37987, B = 21880594, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 21880594 = 1 ∧ iter 77 196925345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21880594 ↔ P 196925345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 519824. -/
theorem cell6_meet : iter 26 21880594 = iter 26 196925345 := by
  decide +kernel
/-- Cell 7 at j = 296: u = 35 + 296*256 = 75811, B = 43667218, arrivals 200/200. -/
theorem cell7_arrivals :
    iter 200 43667218 = 1 ∧ iter 200 393004961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43667218 ↔ P 393004961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4371653. -/
theorem cell7_meet : iter 16 43667218 = iter 16 393004961 := by
  decide +kernel
/-- Cell 8 at j = 296: u = 419 + 296*512 = 151971, B = 87535378, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 87535378 = 1 ∧ iter 128 787818401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87535378 ↔ P 787818401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 6572567. -/
theorem cell8_meet : iter 18 87535378 = iter 18 787818401 := by
  decide +kernel
/-- Cell 9 at j = 296: u = 675 + 296*1024 = 303779, B = 174976786, arrivals 80/80. -/
theorem cell9_arrivals :
    iter 80 174976786 = 1 ∧ iter 80 1574791073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174976786 ↔ P 1574791073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 8313941. -/
theorem cell9_meet : iter 25 174976786 = iter 25 1574791073 := by
  decide +kernel
/-- Cell 10 at j = 296: u = 163 + 296*2048 = 606371, B = 349269778, arrivals 157/157. -/
theorem cell10_arrivals :
    iter 157 349269778 = 1 ∧ iter 157 3143428001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349269778 ↔ P 3143428001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 695. -/
theorem cell10_meet : iter 76 349269778 = iter 76 3143428001 := by
  decide +kernel
/-- Cell 11 at j = 296: u = 1187 + 296*4096 = 1213603, B = 699035410, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 699035410 = 1 ∧ iter 177 6291318689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699035410 ↔ P 6291318689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 2767862. -/
theorem cell11_meet : iter 27 699035410 = iter 27 6291318689 := by
  decide +kernel
/-- Cell 12 at j = 296: u = 7331 + 296*8192 = 2432163, B = 1400925970, arrivals 67/121. -/
theorem cell12_arrivals :
    iter 67 1400925970 = 1 ∧ iter 121 12608333729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1400925970 ↔ P 12608333729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 2. -/
theorem cell12_meet : iter 120 1400925970 = iter 120 12608333729 := by
  decide +kernel
/-- Cell 13 at j = 296: u = 3235 + 296*16384 = 4852899, B = 2795269906, arrivals 87/187. -/
theorem cell13_arrivals :
    iter 87 2795269906 = 1 ∧ iter 187 25157429153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2795269906 ↔ P 25157429153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 2795269906 = iter 186 25157429153 := by
  decide +kernel
/-- Cell 14 at j = 296: u = 11427 + 296*32768 = 9710755, B = 5593394962, arrivals 161/88. -/
theorem cell14_arrivals :
    iter 161 5593394962 = 1 ∧ iter 88 50340554657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5593394962 ↔ P 50340554657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5593394962 ≠ iter k 50340554657 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 296: u = 27811 + 296*131072 = 38825123, B = 22363270930, arrivals 90/182. -/
theorem cell16_arrivals :
    iter 90 22363270930 = 1 ∧ iter 182 201269438369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22363270930 ↔ P 201269438369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 22363270930 = iter 181 201269438369 := by
  decide +kernel
/-- Cell 17 at j = 296: u = 224419 + 296*262144 = 77819043, B = 44823768850, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 44823768850 = 1 ∧ iter 172 403413919649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44823768850 ↔ P 403413919649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 36146. -/
theorem cell17_meet : iter 109 44823768850 = iter 109 403413919649 := by
  decide +kernel
/-- Cell 18 at j = 296: u = 93347 + 296*524288 = 155282595, B = 89442774802, arrivals 165/203. -/
theorem cell18_arrivals :
    iter 165 89442774802 = 1 ∧ iter 203 804984973217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89442774802 ↔ P 804984973217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 89442774802 = iter 202 804984973217 := by
  decide +kernel
/-- Cell 28 at j = 296: u = 409824419 + 296*452984832 = 134493334691, B = 77468160782098, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 77468160782098 = 1 ∧ iter 200 697213447038881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77468160782098 ↔ P 697213447038881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 36395252795. -/
theorem cell28_meet : iter 38 77468160782098 = iter 38 697213447038881 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 296: [1, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 682642 ≠ iter k 6143777 ∧
    iter k 5593394962 ≠ iter k 50340554657 :=
  ⟨cell1_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ296
