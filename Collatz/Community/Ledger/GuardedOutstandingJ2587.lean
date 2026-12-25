set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2587.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2587, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2587 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2587.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2587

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










/-- Cell 0 at j = 2587: u = 0 + 2587*2 = 5174, B = 2980306, arrivals 109/147. -/
theorem cell0_arrivals :
    iter 109 2980306 = 1 ∧ iter 147 26822753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2980306 ↔ P 26822753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 2980306 = iter 146 26822753 := by
  decide +kernel
/-- Cell 1 at j = 2587: u = 1 + 2587*4 = 10349, B = 5961106, arrivals 94/113. -/
theorem cell1_arrivals :
    iter 94 5961106 = 1 ∧ iter 113 53649953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5961106 ↔ P 53649953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5961106 ≠ iter k 53649953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2587: u = 7 + 2587*8 = 20703, B = 11925010, arrivals 84/122. -/
theorem cell2_arrivals :
    iter 84 11925010 = 1 ∧ iter 122 107325089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11925010 ↔ P 107325089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11925010 = iter 121 107325089 := by
  decide +kernel
/-- Cell 3 at j = 2587: u = 11 + 2587*16 = 41403, B = 23848210, arrivals 188/188. -/
theorem cell3_arrivals :
    iter 188 23848210 = 1 ∧ iter 188 214633889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23848210 ↔ P 214633889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 2549558. -/
theorem cell3_meet : iter 27 23848210 = iter 27 214633889 := by
  decide +kernel
/-- Cell 4 at j = 2587: u = 19 + 2587*32 = 82803, B = 47694610, arrivals 116/86. -/
theorem cell4_arrivals :
    iter 116 47694610 = 1 ∧ iter 86 429251489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47694610 ↔ P 429251489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 47694610 = iter 115 429251489 := by
  decide +kernel
/-- Cell 5 at j = 2587: u = 3 + 2587*64 = 165571, B = 95368978, arrivals 144/125. -/
theorem cell5_arrivals :
    iter 144 95368978 = 1 ∧ iter 125 858320801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95368978 ↔ P 858320801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95368978 ≠ iter k 858320801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2587: u = 99 + 2587*128 = 331235, B = 190791442, arrivals 191/153. -/
theorem cell6_arrivals :
    iter 191 190791442 = 1 ∧ iter 153 1717122977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190791442 ↔ P 1717122977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 190791442 = iter 190 1717122977 := by
  decide +kernel
/-- Cell 7 at j = 2587: u = 35 + 2587*256 = 662307, B = 381488914, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 381488914 = 1 ∧ iter 146 3433400225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381488914 ↔ P 3433400225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 652545578. -/
theorem cell7_meet : iter 23 381488914 = iter 23 3433400225 := by
  decide +kernel
/-- Cell 8 at j = 2587: u = 419 + 2587*512 = 1324963, B = 763178770, arrivals 101/166. -/
theorem cell8_arrivals :
    iter 101 763178770 = 1 ∧ iter 166 6868608929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763178770 ↔ P 6868608929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 763178770 ≠ iter k 6868608929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2587: u = 675 + 2587*1024 = 2649763, B = 1526263570, arrivals 156/194. -/
theorem cell9_arrivals :
    iter 156 1526263570 = 1 ∧ iter 194 13736372129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1526263570 ↔ P 13736372129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1526263570 = iter 193 13736372129 := by
  decide +kernel
/-- Cell 10 at j = 2587: u = 163 + 2587*2048 = 5298339, B = 3051843346, arrivals 149/119. -/
theorem cell10_arrivals :
    iter 149 3051843346 = 1 ∧ iter 119 27466590113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3051843346 ↔ P 27466590113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 3051843346 = iter 148 27466590113 := by
  decide +kernel
/-- Cell 11 at j = 2587: u = 1187 + 2587*4096 = 10597539, B = 6104182546, arrivals 96/142. -/
theorem cell11_arrivals :
    iter 96 6104182546 = 1 ∧ iter 142 54937642913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6104182546 ↔ P 54937642913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 6104182546 = iter 141 54937642913 := by
  decide +kernel
/-- Cell 12 at j = 2587: u = 7331 + 2587*8192 = 21200035, B = 12211220242, arrivals 197/216. -/
theorem cell12_arrivals :
    iter 197 12211220242 = 1 ∧ iter 216 109900982177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12211220242 ↔ P 109900982177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12211220242 ≠ iter k 109900982177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2587: u = 3235 + 2587*16384 = 42388643, B = 24415858450, arrivals 263/133. -/
theorem cell13_arrivals :
    iter 263 24415858450 = 1 ∧ iter 133 219742726049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24415858450 ↔ P 219742726049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 262, value 2. -/
theorem cell13_meet : iter 262 24415858450 = iter 262 219742726049 := by
  decide +kernel
/-- Cell 14 at j = 2587: u = 11427 + 2587*32768 = 84782243, B = 48834572050, arrivals 237/237. -/
theorem cell14_arrivals :
    iter 237 48834572050 = 1 ∧ iter 237 439511148449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48834572050 ↔ P 439511148449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 35003. -/
theorem cell14_meet : iter 106 48834572050 = iter 106 439511148449 := by
  decide +kernel
/-- Cell 16 at j = 2587: u = 27811 + 2587*131072 = 339111075, B = 195327979282, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 195327979282 = 1 ∧ iter 136 1757951813537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195327979282 ↔ P 1757951813537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 386704865. -/
theorem cell16_meet : iter 28 195327979282 = iter 28 1757951813537 := by
  decide +kernel
/-- Cell 17 at j = 2587: u = 224419 + 2587*262144 = 678390947, B = 390753185554, arrivals 164/164. -/
theorem cell17_arrivals :
    iter 164 390753185554 = 1 ∧ iter 164 3516778669985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390753185554 ↔ P 3516778669985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 186084056. -/
theorem cell17_meet : iter 57 390753185554 = iter 57 3516778669985 := by
  decide +kernel
/-- Cell 18 at j = 2587: u = 93347 + 2587*524288 = 1356426403, B = 781301608210, arrivals 127/138. -/
theorem cell18_arrivals :
    iter 127 781301608210 = 1 ∧ iter 138 7031714473889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781301608210 ↔ P 7031714473889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 781301608210 ≠ iter k 7031714473889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2587: u = 409824419 + 2587*452984832 = 1172281584803, B = 675234192846610, arrivals 170/292. -/
theorem cell28_arrivals :
    iter 170 675234192846610 = 1 ∧ iter 292 6077107735619489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675234192846610 ↔ P 6077107735619489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 675234192846610 = iter 291 6077107735619489 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2587: [1, 5, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5961106 ≠ iter k 53649953 ∧
    iter k 95368978 ≠ iter k 858320801 ∧
    iter k 763178770 ≠ iter k 6868608929 ∧
    iter k 12211220242 ≠ iter k 109900982177 ∧
    iter k 781301608210 ≠ iter k 7031714473889 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2587
