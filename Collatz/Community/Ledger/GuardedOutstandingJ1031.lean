set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1031.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1031, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1031 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1031.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1031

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










/-- Cell 0 at j = 1031: u = 0 + 1031*2 = 2062, B = 1187794, arrivals 114/98. -/
theorem cell0_arrivals :
    iter 114 1187794 = 1 ∧ iter 98 10690145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187794 ↔ P 10690145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 1187794 = iter 113 10690145 := by
  decide +kernel
/-- Cell 1 at j = 1031: u = 1 + 1031*4 = 4125, B = 2376082, arrivals 80/99. -/
theorem cell1_arrivals :
    iter 80 2376082 = 1 ∧ iter 99 21384737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2376082 ↔ P 21384737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2376082 ≠ iter k 21384737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1031: u = 7 + 1031*8 = 8255, B = 4754962, arrivals 184/116. -/
theorem cell2_arrivals :
    iter 184 4754962 = 1 ∧ iter 116 42794657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4754962 ↔ P 42794657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 4754962 = iter 183 42794657 := by
  decide +kernel
/-- Cell 3 at j = 1031: u = 11 + 1031*16 = 16507, B = 9508114, arrivals 174/71. -/
theorem cell3_arrivals :
    iter 174 9508114 = 1 ∧ iter 71 85573025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9508114 ↔ P 85573025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9508114 ≠ iter k 85573025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1031: u = 19 + 1031*32 = 33011, B = 19014418, arrivals 118/102. -/
theorem cell4_arrivals :
    iter 118 19014418 = 1 ∧ iter 102 171129761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19014418 ↔ P 171129761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 19014418 = iter 117 171129761 := by
  decide +kernel
/-- Cell 5 at j = 1031: u = 3 + 1031*64 = 65987, B = 38008594, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 38008594 = 1 ∧ iter 119 342077345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38008594 ↔ P 342077345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 5417882. -/
theorem cell5_meet : iter 25 38008594 = iter 25 342077345 := by
  decide +kernel
/-- Cell 6 at j = 1031: u = 99 + 1031*128 = 132067, B = 76070674, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 76070674 = 1 ∧ iter 120 684636065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76070674 ↔ P 684636065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 24397625. -/
theorem cell6_meet : iter 27 76070674 = iter 27 684636065 := by
  decide +kernel
/-- Cell 7 at j = 1031: u = 35 + 1031*256 = 263971, B = 152047378, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 152047378 = 1 ∧ iter 121 1368426401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152047378 ↔ P 1368426401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 4816307. -/
theorem cell7_meet : iter 24 152047378 = iter 24 1368426401 := by
  decide +kernel
/-- Cell 8 at j = 1031: u = 419 + 1031*512 = 528291, B = 304295698, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 304295698 = 1 ∧ iter 133 2738661281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304295698 ↔ P 2738661281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 160832. -/
theorem cell8_meet : iter 41 304295698 = iter 41 2738661281 := by
  decide +kernel
/-- Cell 9 at j = 1031: u = 675 + 1031*1024 = 1056419, B = 608497426, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 608497426 = 1 ∧ iter 107 5476476833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608497426 ↔ P 5476476833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 78, value 911. -/
theorem cell9_meet : iter 78 608497426 = iter 78 5476476833 := by
  decide +kernel
/-- Cell 10 at j = 1031: u = 163 + 1031*2048 = 2111651, B = 1216311058, arrivals 108/124. -/
theorem cell10_arrivals :
    iter 108 1216311058 = 1 ∧ iter 124 10946799521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216311058 ↔ P 10946799521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 1216311058 = iter 123 10946799521 := by
  decide +kernel
/-- Cell 11 at j = 1031: u = 1187 + 1031*4096 = 4224163, B = 2433117970, arrivals 125/266. -/
theorem cell11_arrivals :
    iter 125 2433117970 = 1 ∧ iter 266 21898061729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2433117970 ↔ P 21898061729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2433117970 ≠ iter k 21898061729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1031: u = 7331 + 1031*8192 = 8453283, B = 4869091090, arrivals 194/183. -/
theorem cell12_arrivals :
    iter 194 4869091090 = 1 ∧ iter 183 43821819809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4869091090 ↔ P 43821819809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4869091090 ≠ iter k 43821819809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1031: u = 3235 + 1031*16384 = 16895139, B = 9731600146, arrivals 81/81. -/
theorem cell13_arrivals :
    iter 81 9731600146 = 1 ∧ iter 81 87584401313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9731600146 ↔ P 87584401313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 15430484. -/
theorem cell13_meet : iter 41 9731600146 = iter 41 87584401313 := by
  decide +kernel
/-- Cell 14 at j = 1031: u = 11427 + 1031*32768 = 33795235, B = 19466055442, arrivals 193/269. -/
theorem cell14_arrivals :
    iter 193 19466055442 = 1 ∧ iter 269 175194498977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19466055442 ↔ P 175194498977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 268, value 2. -/
theorem cell14_meet : iter 268 19466055442 = iter 268 175194498977 := by
  decide +kernel
/-- Cell 16 at j = 1031: u = 27811 + 1031*131072 = 135163043, B = 77853912850, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 77853912850 = 1 ∧ iter 187 700685215649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77853912850 ↔ P 700685215649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 13716182. -/
theorem cell16_meet : iter 41 77853912850 = iter 41 700685215649 := by
  decide +kernel
/-- Cell 17 at j = 1031: u = 224419 + 1031*262144 = 270494883, B = 155805052690, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 155805052690 = 1 ∧ iter 131 1402245474209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155805052690 ↔ P 1402245474209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 173. -/
theorem cell17_meet : iter 109 155805052690 = iter 109 1402245474209 := by
  decide +kernel
/-- Cell 18 at j = 1031: u = 93347 + 1031*524288 = 540634275, B = 311405342482, arrivals 189/197. -/
theorem cell18_arrivals :
    iter 189 311405342482 = 1 ∧ iter 197 2802648082337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311405342482 ↔ P 2802648082337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 311405342482 = iter 196 2802648082337 := by
  decide +kernel
/-- Cell 28 at j = 1031: u = 409824419 + 1031*452984832 = 467437186211, B = 269243819257618, arrivals 213/259. -/
theorem cell28_arrivals :
    iter 213 269243819257618 = 1 ∧ iter 259 2423194373318561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269243819257618 ↔ P 2423194373318561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 269243819257618 = iter 258 2423194373318561 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1031: [1, 3, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2376082 ≠ iter k 21384737 ∧
    iter k 9508114 ≠ iter k 85573025 ∧
    iter k 2433117970 ≠ iter k 21898061729 ∧
    iter k 4869091090 ≠ iter k 43821819809 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1031
