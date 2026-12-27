set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1873.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1873, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1873 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1873.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1873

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










/-- Cell 0 at j = 1873: u = 0 + 1873*2 = 3746, B = 2157778, arrivals 194/156. -/
theorem cell0_arrivals :
    iter 194 2157778 = 1 ∧ iter 156 19420001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2157778 ↔ P 19420001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 193, value 2. -/
theorem cell0_meet : iter 193 2157778 = iter 193 19420001 := by
  decide +kernel
/-- Cell 1 at j = 1873: u = 1 + 1873*4 = 7493, B = 4316050, arrivals 176/84. -/
theorem cell1_arrivals :
    iter 176 4316050 = 1 ∧ iter 84 38844449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4316050 ↔ P 38844449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 4316050 = iter 175 38844449 := by
  decide +kernel
/-- Cell 2 at j = 1873: u = 7 + 1873*8 = 14991, B = 8634898, arrivals 112/131. -/
theorem cell2_arrivals :
    iter 112 8634898 = 1 ∧ iter 131 77714081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8634898 ↔ P 77714081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8634898 ≠ iter k 77714081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1873: u = 11 + 1873*16 = 29979, B = 17267986, arrivals 113/140. -/
theorem cell3_arrivals :
    iter 113 17267986 = 1 ∧ iter 140 155411873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17267986 ↔ P 155411873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17267986 ≠ iter k 155411873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1873: u = 19 + 1873*32 = 59955, B = 34534162, arrivals 179/114. -/
theorem cell4_arrivals :
    iter 179 34534162 = 1 ∧ iter 114 310807457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34534162 ↔ P 310807457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34534162 ≠ iter k 310807457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1873: u = 3 + 1873*64 = 119875, B = 69048082, arrivals 180/88. -/
theorem cell5_arrivals :
    iter 180 69048082 = 1 ∧ iter 88 621432737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69048082 ↔ P 621432737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 179, value 2. -/
theorem cell5_meet : iter 179 69048082 = iter 179 621432737 := by
  decide +kernel
/-- Cell 6 at j = 1873: u = 99 + 1873*128 = 239843, B = 138149650, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 138149650 = 1 ∧ iter 143 1243346849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138149650 ↔ P 1243346849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 17504309. -/
theorem cell6_meet : iter 22 138149650 = iter 22 1243346849 := by
  decide +kernel
/-- Cell 7 at j = 1873: u = 35 + 1873*256 = 479523, B = 276205330, arrivals 247/247. -/
theorem cell7_arrivals :
    iter 247 276205330 = 1 ∧ iter 247 2485847969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276205330 ↔ P 2485847969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 41477582. -/
theorem cell7_meet : iter 17 276205330 = iter 17 2485847969 := by
  decide +kernel
/-- Cell 8 at j = 1873: u = 419 + 1873*512 = 959395, B = 552611602, arrivals 156/140. -/
theorem cell8_arrivals :
    iter 156 552611602 = 1 ∧ iter 140 4973504417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552611602 ↔ P 4973504417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 552611602 = iter 155 4973504417 := by
  decide +kernel
/-- Cell 9 at j = 1873: u = 675 + 1873*1024 = 1918627, B = 1105129234, arrivals 157/184. -/
theorem cell9_arrivals :
    iter 157 1105129234 = 1 ∧ iter 184 9946163105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105129234 ↔ P 9946163105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1105129234 ≠ iter k 9946163105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1873: u = 163 + 1873*2048 = 3836067, B = 2209574674, arrivals 204/166. -/
theorem cell10_arrivals :
    iter 204 2209574674 = 1 ∧ iter 166 19886172065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2209574674 ↔ P 19886172065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 2209574674 = iter 203 19886172065 := by
  decide +kernel
/-- Cell 11 at j = 1873: u = 1187 + 1873*4096 = 7672995, B = 4419645202, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4419645202 = 1 ∧ iter 167 39776806817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4419645202 ↔ P 39776806817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 101026496. -/
theorem cell11_meet : iter 53 4419645202 = iter 53 39776806817 := by
  decide +kernel
/-- Cell 12 at j = 1873: u = 7331 + 1873*8192 = 15350947, B = 8842145554, arrivals 141/214. -/
theorem cell12_arrivals :
    iter 141 8842145554 = 1 ∧ iter 214 79579309985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8842145554 ↔ P 79579309985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8842145554 ≠ iter k 79579309985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1873: u = 3235 + 1873*16384 = 30690467, B = 17677709074, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 17677709074 = 1 ∧ iter 145 159099381665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17677709074 ↔ P 159099381665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 1997741. -/
theorem cell13_meet : iter 67 17677709074 = iter 67 159099381665 := by
  decide +kernel
/-- Cell 14 at j = 1873: u = 11427 + 1873*32768 = 61385891, B = 35358273298, arrivals 170/124. -/
theorem cell14_arrivals :
    iter 170 35358273298 = 1 ∧ iter 124 318224459681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35358273298 ↔ P 318224459681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 35358273298 = iter 169 318224459681 := by
  decide +kernel
/-- Cell 16 at j = 1873: u = 27811 + 1873*131072 = 245525667, B = 141422784274, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 141422784274 = 1 ∧ iter 148 1272805058465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141422784274 ↔ P 1272805058465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 49831292. -/
theorem cell16_meet : iter 40 141422784274 = iter 40 1272805058465 := by
  decide +kernel
/-- Cell 17 at j = 1873: u = 224419 + 1873*262144 = 491220131, B = 282942795538, arrivals 192/135. -/
theorem cell17_arrivals :
    iter 192 282942795538 = 1 ∧ iter 135 2546485159841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282942795538 ↔ P 2546485159841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 282942795538 ≠ iter k 2546485159841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1873: u = 93347 + 1873*524288 = 982084771, B = 565680828178, arrivals 150/234. -/
theorem cell18_arrivals :
    iter 150 565680828178 = 1 ∧ iter 234 5091127453601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565680828178 ↔ P 5091127453601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 233, value 2. -/
theorem cell18_meet : iter 233 565680828178 = iter 233 5091127453601 := by
  decide +kernel
/-- Cell 28 at j = 1873: u = 409824419 + 1873*452984832 = 848850414755, B = 488937838898962, arrivals 155/190. -/
theorem cell28_arrivals :
    iter 155 488937838898962 = 1 ∧ iter 190 4400440550090657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488937838898962 ↔ P 4400440550090657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 488937838898962 ≠ iter k 4400440550090657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1873: [2, 3, 4, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8634898 ≠ iter k 77714081 ∧
    iter k 17267986 ≠ iter k 155411873 ∧
    iter k 34534162 ≠ iter k 310807457 ∧
    iter k 1105129234 ≠ iter k 9946163105 ∧
    iter k 8842145554 ≠ iter k 79579309985 ∧
    iter k 282942795538 ≠ iter k 2546485159841 ∧
    iter k 488937838898962 ≠ iter k 4400440550090657 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1873
