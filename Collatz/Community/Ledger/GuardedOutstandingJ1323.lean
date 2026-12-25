set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1323.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1323, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1323 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1323.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1323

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










/-- Cell 0 at j = 1323: u = 0 + 1323*2 = 2646, B = 1524178, arrivals 57/184. -/
theorem cell0_arrivals :
    iter 57 1524178 = 1 ∧ iter 184 13717601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1524178 ↔ P 13717601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1524178 ≠ iter k 13717601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1323: u = 1 + 1323*4 = 5293, B = 3048850, arrivals 74/58. -/
theorem cell1_arrivals :
    iter 74 3048850 = 1 ∧ iter 58 27439649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3048850 ↔ P 27439649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 3048850 = iter 73 27439649 := by
  decide +kernel
/-- Cell 2 at j = 1323: u = 7 + 1323*8 = 10591, B = 6100498, arrivals 167/83. -/
theorem cell2_arrivals :
    iter 167 6100498 = 1 ∧ iter 83 54904481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6100498 ↔ P 54904481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6100498 = iter 166 54904481 := by
  decide +kernel
/-- Cell 3 at j = 1323: u = 11 + 1323*16 = 21179, B = 12199186, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 12199186 = 1 ∧ iter 92 109792673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12199186 ↔ P 109792673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 1226. -/
theorem cell3_meet : iter 64 12199186 = iter 64 109792673 := by
  decide +kernel
/-- Cell 4 at j = 1323: u = 19 + 1323*32 = 42355, B = 24396562, arrivals 61/131. -/
theorem cell4_arrivals :
    iter 61 24396562 = 1 ∧ iter 131 219569057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24396562 ↔ P 219569057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 24396562 = iter 130 219569057 := by
  decide +kernel
/-- Cell 5 at j = 1323: u = 3 + 1323*64 = 84675, B = 48772882, arrivals 189/189. -/
theorem cell5_arrivals :
    iter 189 48772882 = 1 ∧ iter 189 438955937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48772882 ↔ P 438955937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 220223. -/
theorem cell5_meet : iter 49 48772882 = iter 49 438955937 := by
  decide +kernel
/-- Cell 6 at j = 1323: u = 99 + 1323*128 = 169443, B = 97599250, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 97599250 = 1 ∧ iter 87 878393249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97599250 ↔ P 878393249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 244550. -/
theorem cell6_meet : iter 34 97599250 = iter 34 878393249 := by
  decide +kernel
/-- Cell 7 at j = 1323: u = 35 + 1323*256 = 338723, B = 195104530, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 195104530 = 1 ∧ iter 96 1755940769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195104530 ↔ P 1755940769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 98883200. -/
theorem cell7_meet : iter 20 195104530 = iter 20 1755940769 := by
  decide +kernel
/-- Cell 8 at j = 1323: u = 419 + 1323*512 = 677795, B = 390410002, arrivals 173/135. -/
theorem cell8_arrivals :
    iter 173 390410002 = 1 ∧ iter 135 3513690017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390410002 ↔ P 3513690017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 390410002 = iter 172 3513690017 := by
  decide +kernel
/-- Cell 9 at j = 1323: u = 675 + 1323*1024 = 1355427, B = 780726034, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 780726034 = 1 ∧ iter 155 7026534305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780726034 ↔ P 7026534305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 5868677. -/
theorem cell9_meet : iter 34 780726034 = iter 34 7026534305 := by
  decide +kernel
/-- Cell 10 at j = 1323: u = 163 + 1323*2048 = 2709667, B = 1560768274, arrivals 67/102. -/
theorem cell10_arrivals :
    iter 67 1560768274 = 1 ∧ iter 102 14046914465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1560768274 ↔ P 14046914465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1560768274 ≠ iter k 14046914465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1323: u = 1187 + 1323*4096 = 5420195, B = 3122032402, arrivals 103/203. -/
theorem cell11_arrivals :
    iter 103 3122032402 = 1 ∧ iter 203 28098291617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3122032402 ↔ P 28098291617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 3122032402 = iter 202 28098291617 := by
  decide +kernel
/-- Cell 12 at j = 1323: u = 7331 + 1323*8192 = 10845347, B = 6246919954, arrivals 101/177. -/
theorem cell12_arrivals :
    iter 101 6246919954 = 1 ∧ iter 177 56222279585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6246919954 ↔ P 56222279585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6246919954 = iter 176 56222279585 := by
  decide +kernel
/-- Cell 13 at j = 1323: u = 3235 + 1323*16384 = 21679267, B = 12487257874, arrivals 178/243. -/
theorem cell13_arrivals :
    iter 178 12487257874 = 1 ∧ iter 243 112385320865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12487257874 ↔ P 112385320865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12487257874 ≠ iter k 112385320865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1323: u = 11427 + 1323*32768 = 43363491, B = 24977370898, arrivals 168/125. -/
theorem cell14_arrivals :
    iter 168 24977370898 = 1 ∧ iter 125 224796338081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24977370898 ↔ P 224796338081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24977370898 ≠ iter k 224796338081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1323: u = 27811 + 1323*131072 = 173436067, B = 99899174674, arrivals 143/181. -/
theorem cell16_arrivals :
    iter 143 99899174674 = 1 ∧ iter 181 899092572065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99899174674 ↔ P 899092572065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 99899174674 = iter 180 899092572065 := by
  decide +kernel
/-- Cell 17 at j = 1323: u = 224419 + 1323*262144 = 347040931, B = 199895576338, arrivals 144/239. -/
theorem cell17_arrivals :
    iter 144 199895576338 = 1 ∧ iter 239 1799060187041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199895576338 ↔ P 1799060187041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 199895576338 ≠ iter k 1799060187041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1323: u = 93347 + 1323*524288 = 693726371, B = 399586389778, arrivals 248/175. -/
theorem cell18_arrivals :
    iter 248 399586389778 = 1 ∧ iter 175 3596277508001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399586389778 ↔ P 3596277508001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 399586389778 ≠ iter k 3596277508001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1323: u = 409824419 + 1323*452984832 = 599708757155, B = 345432244121362, arrivals 299/299. -/
theorem cell28_arrivals :
    iter 299 345432244121362 = 1 ∧ iter 299 3108890197092257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345432244121362 ↔ P 3108890197092257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 410789571248. -/
theorem cell28_meet : iter 43 345432244121362 = iter 43 3108890197092257 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1323: [0, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1524178 ≠ iter k 13717601 ∧
    iter k 1560768274 ≠ iter k 14046914465 ∧
    iter k 12487257874 ≠ iter k 112385320865 ∧
    iter k 24977370898 ≠ iter k 224796338081 ∧
    iter k 199895576338 ≠ iter k 1799060187041 ∧
    iter k 399586389778 ≠ iter k 3596277508001 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1323
