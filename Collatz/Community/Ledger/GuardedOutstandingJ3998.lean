set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3998.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3998, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3998 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3998.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3998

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










/-- Cell 0 at j = 3998: u = 0 + 3998*2 = 7996, B = 4605778, arrivals 138/154. -/
theorem cell0_arrivals :
    iter 138 4605778 = 1 ∧ iter 154 41452001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4605778 ↔ P 41452001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4605778 = iter 153 41452001 := by
  decide +kernel
/-- Cell 1 at j = 3998: u = 1 + 3998*4 = 15993, B = 9212050, arrivals 193/109. -/
theorem cell1_arrivals :
    iter 193 9212050 = 1 ∧ iter 109 82908449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9212050 ↔ P 82908449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 9212050 = iter 192 82908449 := by
  decide +kernel
/-- Cell 2 at j = 3998: u = 7 + 3998*8 = 31991, B = 18426898, arrivals 148/175. -/
theorem cell2_arrivals :
    iter 148 18426898 = 1 ∧ iter 175 165842081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18426898 ↔ P 165842081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18426898 ≠ iter k 165842081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3998: u = 11 + 3998*16 = 63979, B = 36851986, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 36851986 = 1 ∧ iter 149 331667873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36851986 ↔ P 331667873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 4432232. -/
theorem cell3_meet : iter 30 36851986 = iter 30 331667873 := by
  decide +kernel
/-- Cell 4 at j = 3998: u = 19 + 3998*32 = 127955, B = 73702162, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 73702162 = 1 ∧ iter 131 663319457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73702162 ↔ P 663319457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 20. -/
theorem cell4_meet : iter 125 73702162 = iter 125 663319457 := by
  decide +kernel
/-- Cell 5 at j = 3998: u = 3 + 3998*64 = 255875, B = 147384082, arrivals 113/151. -/
theorem cell5_arrivals :
    iter 113 147384082 = 1 ∧ iter 151 1326456737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147384082 ↔ P 1326456737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 147384082 = iter 150 1326456737 := by
  decide +kernel
/-- Cell 6 at j = 3998: u = 99 + 3998*128 = 511843, B = 294821650, arrivals 152/198. -/
theorem cell6_arrivals :
    iter 152 294821650 = 1 ∧ iter 198 2653394849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294821650 ↔ P 2653394849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 294821650 = iter 197 2653394849 := by
  decide +kernel
/-- Cell 7 at j = 3998: u = 35 + 3998*256 = 1023523, B = 589549330, arrivals 172/134. -/
theorem cell7_arrivals :
    iter 172 589549330 = 1 ∧ iter 134 5305943969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589549330 ↔ P 5305943969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 589549330 = iter 171 5305943969 := by
  decide +kernel
/-- Cell 8 at j = 3998: u = 419 + 3998*512 = 2047395, B = 1179299602, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1179299602 = 1 ∧ iter 154 10613696417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179299602 ↔ P 10613696417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 132821012. -/
theorem cell8_meet : iter 19 1179299602 = iter 19 10613696417 := by
  decide +kernel
/-- Cell 9 at j = 3998: u = 675 + 3998*1024 = 4094627, B = 2358505234, arrivals 82/136. -/
theorem cell9_arrivals :
    iter 82 2358505234 = 1 ∧ iter 136 21226547105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2358505234 ↔ P 21226547105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 2358505234 = iter 135 21226547105 := by
  decide +kernel
/-- Cell 10 at j = 3998: u = 163 + 3998*2048 = 8188067, B = 4716326674, arrivals 164/213. -/
theorem cell10_arrivals :
    iter 164 4716326674 = 1 ∧ iter 213 42446940065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4716326674 ↔ P 42446940065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4716326674 ≠ iter k 42446940065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3998: u = 1187 + 3998*4096 = 16376995, B = 9433149202, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9433149202 = 1 ∧ iter 119 84898342817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9433149202 ↔ P 84898342817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 112052909. -/
theorem cell11_meet : iter 27 9433149202 = iter 27 84898342817 := by
  decide +kernel
/-- Cell 12 at j = 3998: u = 7331 + 3998*8192 = 32758947, B = 18869153554, arrivals 158/120. -/
theorem cell12_arrivals :
    iter 158 18869153554 = 1 ∧ iter 120 169822381985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18869153554 ↔ P 169822381985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18869153554 = iter 157 169822381985 := by
  decide +kernel
/-- Cell 13 at j = 3998: u = 3235 + 3998*16384 = 65506467, B = 37731725074, arrivals 167/224. -/
theorem cell13_arrivals :
    iter 167 37731725074 = 1 ∧ iter 224 339585525665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37731725074 ↔ P 339585525665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37731725074 ≠ iter k 339585525665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3998: u = 11427 + 3998*32768 = 131017891, B = 75466305298, arrivals 168/122. -/
theorem cell14_arrivals :
    iter 168 75466305298 = 1 ∧ iter 122 679196747681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75466305298 ↔ P 679196747681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 75466305298 = iter 167 679196747681 := by
  decide +kernel
/-- Cell 16 at j = 3998: u = 27811 + 3998*131072 = 524053667, B = 301854912274, arrivals 200/124. -/
theorem cell16_arrivals :
    iter 200 301854912274 = 1 ∧ iter 124 2716694210465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301854912274 ↔ P 2716694210465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 301854912274 = iter 199 2716694210465 := by
  decide +kernel
/-- Cell 17 at j = 3998: u = 224419 + 3998*262144 = 1048276131, B = 603807051538, arrivals 163/139. -/
theorem cell17_arrivals :
    iter 163 603807051538 = 1 ∧ iter 139 5434263463841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603807051538 ↔ P 5434263463841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 603807051538 = iter 162 5434263463841 := by
  decide +kernel
/-- Cell 18 at j = 3998: u = 93347 + 3998*524288 = 2096196771, B = 1207409340178, arrivals 240/229. -/
theorem cell18_arrivals :
    iter 240 1207409340178 = 1 ∧ iter 229 10866684061601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207409340178 ↔ P 10866684061601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1207409340178 ≠ iter k 10866684061601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3998: u = 409824419 + 3998*452984832 = 1811443182755, B = 1043391273266962, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1043391273266962 = 1 ∧ iter 226 9390521459402657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043391273266962 ↔ P 9390521459402657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 130, value 7896404. -/
theorem cell28_meet : iter 130 1043391273266962 = iter 130 9390521459402657 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3998: [2, 10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18426898 ≠ iter k 165842081 ∧
    iter k 4716326674 ≠ iter k 42446940065 ∧
    iter k 37731725074 ≠ iter k 339585525665 ∧
    iter k 1207409340178 ≠ iter k 10866684061601 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3998
