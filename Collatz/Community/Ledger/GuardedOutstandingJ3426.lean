set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3426.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3426, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3426 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3426.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3426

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










/-- Cell 0 at j = 3426: u = 0 + 3426*2 = 6852, B = 3946834, arrivals 84/187. -/
theorem cell0_arrivals :
    iter 84 3946834 = 1 ∧ iter 187 35521505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3946834 ↔ P 35521505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3946834 ≠ iter k 35521505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3426: u = 1 + 3426*4 = 13705, B = 7894162, arrivals 96/115. -/
theorem cell1_arrivals :
    iter 96 7894162 = 1 ∧ iter 115 71047457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7894162 ↔ P 71047457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7894162 ≠ iter k 71047457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3426: u = 7 + 3426*8 = 27415, B = 15791122, arrivals 227/116. -/
theorem cell2_arrivals :
    iter 227 15791122 = 1 ∧ iter 116 142120097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15791122 ↔ P 142120097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15791122 ≠ iter k 142120097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3426: u = 11 + 3426*16 = 54827, B = 31580434, arrivals 228/117. -/
theorem cell3_arrivals :
    iter 228 31580434 = 1 ∧ iter 117 284223905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31580434 ↔ P 284223905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31580434 ≠ iter k 284223905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3426: u = 19 + 3426*32 = 109651, B = 63159058, arrivals 186/164. -/
theorem cell4_arrivals :
    iter 186 63159058 = 1 ∧ iter 164 568431521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63159058 ↔ P 568431521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 63159058 = iter 185 568431521 := by
  decide +kernel
/-- Cell 5 at j = 3426: u = 3 + 3426*64 = 219267, B = 126297874, arrivals 192/119. -/
theorem cell5_arrivals :
    iter 192 126297874 = 1 ∧ iter 119 1136680865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126297874 ↔ P 1136680865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126297874 ≠ iter k 1136680865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3426: u = 99 + 3426*128 = 438627, B = 252649234, arrivals 166/193. -/
theorem cell6_arrivals :
    iter 166 252649234 = 1 ∧ iter 193 2273843105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252649234 ↔ P 2273843105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252649234 ≠ iter k 2273843105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3426: u = 35 + 3426*256 = 877091, B = 505204498, arrivals 259/121. -/
theorem cell7_arrivals :
    iter 259 505204498 = 1 ∧ iter 121 4546840481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505204498 ↔ P 4546840481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 258, value 2. -/
theorem cell7_meet : iter 258 505204498 = iter 258 4546840481 := by
  decide +kernel
/-- Cell 8 at j = 3426: u = 419 + 3426*512 = 1754531, B = 1010609938, arrivals 141/160. -/
theorem cell8_arrivals :
    iter 141 1010609938 = 1 ∧ iter 160 9095489441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010609938 ↔ P 9095489441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1010609938 ≠ iter k 9095489441 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3426: u = 675 + 3426*1024 = 3508899, B = 2021125906, arrivals 123/191. -/
theorem cell9_arrivals :
    iter 123 2021125906 = 1 ∧ iter 191 18190133153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2021125906 ↔ P 18190133153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 2021125906 = iter 190 18190133153 := by
  decide +kernel
/-- Cell 10 at j = 3426: u = 163 + 3426*2048 = 7016611, B = 4041568018, arrivals 94/197. -/
theorem cell10_arrivals :
    iter 94 4041568018 = 1 ∧ iter 197 36374112161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4041568018 ↔ P 36374112161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4041568018 ≠ iter k 36374112161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3426: u = 1187 + 3426*4096 = 14034083, B = 8083631890, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 8083631890 = 1 ∧ iter 125 72752687009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8083631890 ↔ P 72752687009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 40509488. -/
theorem cell11_meet : iter 33 8083631890 = iter 33 72752687009 := by
  decide +kernel
/-- Cell 12 at j = 3426: u = 7331 + 3426*8192 = 28073123, B = 16170118930, arrivals 126/110. -/
theorem cell12_arrivals :
    iter 126 16170118930 = 1 ∧ iter 110 145531070369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16170118930 ↔ P 145531070369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 16170118930 = iter 125 145531070369 := by
  decide +kernel
/-- Cell 13 at j = 3426: u = 3235 + 3426*16384 = 56134819, B = 32333655826, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 32333655826 = 1 ∧ iter 200 291002902433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32333655826 ↔ P 291002902433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 112, value 3260. -/
theorem cell13_meet : iter 112 32333655826 = iter 112 291002902433 := by
  decide +kernel
/-- Cell 14 at j = 3426: u = 11427 + 3426*32768 = 112274595, B = 64670166802, arrivals 112/174. -/
theorem cell14_arrivals :
    iter 112 64670166802 = 1 ∧ iter 174 582031501217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64670166802 ↔ P 582031501217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 64670166802 = iter 173 582031501217 := by
  decide +kernel
/-- Cell 16 at j = 3426: u = 27811 + 3426*131072 = 449080483, B = 258670358290, arrivals 119/130. -/
theorem cell16_arrivals :
    iter 119 258670358290 = 1 ∧ iter 130 2328033224609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258670358290 ↔ P 2328033224609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258670358290 ≠ iter k 2328033224609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3426: u = 224419 + 3426*262144 = 898329763, B = 517437943570, arrivals 158/166. -/
theorem cell17_arrivals :
    iter 158 517437943570 = 1 ∧ iter 166 4656941492129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517437943570 ↔ P 4656941492129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 517437943570 = iter 165 4656941492129 := by
  decide +kernel
/-- Cell 18 at j = 3426: u = 93347 + 3426*524288 = 1796304035, B = 1034671124242, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 1034671124242 = 1 ∧ iter 216 9312040118177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034671124242 ↔ P 9312040118177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 84665. -/
theorem cell18_meet : iter 144 1034671124242 = iter 144 9312040118177 := by
  decide +kernel
/-- Cell 28 at j = 3426: u = 409824419 + 3426*452984832 = 1552335858851, B = 894145454698258, arrivals 332/210. -/
theorem cell28_arrivals :
    iter 332 894145454698258 = 1 ∧ iter 210 8047309092284321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894145454698258 ↔ P 8047309092284321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 331, value 2. -/
theorem cell28_meet : iter 331 894145454698258 = iter 331 8047309092284321 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3426: [0, 1, 2, 3, 5, 6, 8, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3946834 ≠ iter k 35521505 ∧
    iter k 7894162 ≠ iter k 71047457 ∧
    iter k 15791122 ≠ iter k 142120097 ∧
    iter k 31580434 ≠ iter k 284223905 ∧
    iter k 126297874 ≠ iter k 1136680865 ∧
    iter k 252649234 ≠ iter k 2273843105 ∧
    iter k 1010609938 ≠ iter k 9095489441 ∧
    iter k 4041568018 ≠ iter k 36374112161 ∧
    iter k 258670358290 ≠ iter k 2328033224609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3426
