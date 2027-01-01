set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4054.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4054, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4054 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4054.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4054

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










/-- Cell 0 at j = 4054: u = 0 + 4054*2 = 8108, B = 4670290, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4670290 = 1 ∧ iter 127 42032609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4670290 ↔ P 42032609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 47. -/
theorem cell0_meet : iter 61 4670290 = iter 61 42032609 := by
  decide +kernel
/-- Cell 1 at j = 4054: u = 1 + 4054*4 = 16217, B = 9341074, arrivals 82/136. -/
theorem cell1_arrivals :
    iter 82 9341074 = 1 ∧ iter 136 84069665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9341074 ↔ P 84069665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9341074 = iter 135 84069665 := by
  decide +kernel
/-- Cell 2 at j = 4054: u = 7 + 4054*8 = 32439, B = 18684946, arrivals 148/189. -/
theorem cell2_arrivals :
    iter 148 18684946 = 1 ∧ iter 189 168164513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18684946 ↔ P 168164513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18684946 ≠ iter k 168164513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4054: u = 11 + 4054*16 = 64875, B = 37368082, arrivals 84/106. -/
theorem cell3_arrivals :
    iter 84 37368082 = 1 ∧ iter 106 336312737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37368082 ↔ P 336312737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 37368082 = iter 105 336312737 := by
  decide +kernel
/-- Cell 4 at j = 4054: u = 19 + 4054*32 = 129747, B = 74734354, arrivals 150/85. -/
theorem cell4_arrivals :
    iter 150 74734354 = 1 ∧ iter 85 672609185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74734354 ↔ P 672609185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74734354 ≠ iter k 672609185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4054: u = 3 + 4054*64 = 259459, B = 149448466, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 149448466 = 1 ∧ iter 132 1345036193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149448466 ↔ P 1345036193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 3125. -/
theorem cell5_meet : iter 52 149448466 = iter 52 1345036193 := by
  decide +kernel
/-- Cell 6 at j = 4054: u = 99 + 4054*128 = 519011, B = 298950418, arrivals 109/209. -/
theorem cell6_arrivals :
    iter 109 298950418 = 1 ∧ iter 209 2690553761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298950418 ↔ P 2690553761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 298950418 = iter 208 2690553761 := by
  decide +kernel
/-- Cell 7 at j = 4054: u = 35 + 4054*256 = 1037859, B = 597806866, arrivals 183/134. -/
theorem cell7_arrivals :
    iter 183 597806866 = 1 ∧ iter 134 5380261793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597806866 ↔ P 5380261793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 597806866 ≠ iter k 5380261793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4054: u = 419 + 4054*512 = 2076067, B = 1195814674, arrivals 195/154. -/
theorem cell8_arrivals :
    iter 195 1195814674 = 1 ∧ iter 154 10762332065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195814674 ↔ P 10762332065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1195814674 ≠ iter k 10762332065 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4054: u = 675 + 4054*1024 = 4151971, B = 2391535378, arrivals 196/155. -/
theorem cell9_arrivals :
    iter 196 2391535378 = 1 ∧ iter 155 21523818401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2391535378 ↔ P 21523818401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2391535378 ≠ iter k 21523818401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4054: u = 163 + 4054*2048 = 8302755, B = 4782386962, arrivals 156/145. -/
theorem cell10_arrivals :
    iter 156 4782386962 = 1 ∧ iter 145 43041482657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4782386962 ↔ P 43041482657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4782386962 ≠ iter k 43041482657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4054: u = 1187 + 4054*4096 = 16606371, B = 9565269778, arrivals 130/92. -/
theorem cell11_arrivals :
    iter 130 9565269778 = 1 ∧ iter 92 86087428001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9565269778 ↔ P 86087428001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 9565269778 = iter 129 86087428001 := by
  decide +kernel
/-- Cell 12 at j = 4054: u = 7331 + 4054*8192 = 33217699, B = 19133394706, arrivals 223/158. -/
theorem cell12_arrivals :
    iter 223 19133394706 = 1 ∧ iter 158 172200552353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19133394706 ↔ P 172200552353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19133394706 ≠ iter k 172200552353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4054: u = 3235 + 4054*16384 = 66423971, B = 38260207378, arrivals 189/200. -/
theorem cell13_arrivals :
    iter 189 38260207378 = 1 ∧ iter 200 344341866401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38260207378 ↔ P 344341866401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38260207378 ≠ iter k 344341866401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4054: u = 11427 + 4054*32768 = 132852899, B = 76523269906, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 76523269906 = 1 ∧ iter 198 688709429153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76523269906 ↔ P 688709429153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 121, value 98840. -/
theorem cell14_meet : iter 121 76523269906 = iter 121 688709429153 := by
  decide +kernel
/-- Cell 16 at j = 4054: u = 27811 + 4054*131072 = 531393699, B = 306082770706, arrivals 181/292. -/
theorem cell16_arrivals :
    iter 181 306082770706 = 1 ∧ iter 292 2754744936353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306082770706 ↔ P 2754744936353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 306082770706 ≠ iter k 2754744936353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4054: u = 224419 + 4054*262144 = 1062956195, B = 612262768402, arrivals 98/120. -/
theorem cell17_arrivals :
    iter 98 612262768402 = 1 ∧ iter 120 5510364915617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612262768402 ↔ P 5510364915617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 2. -/
theorem cell17_meet : iter 119 612262768402 = iter 119 5510364915617 := by
  decide +kernel
/-- Cell 18 at j = 4054: u = 93347 + 4054*524288 = 2125556899, B = 1224320773906, arrivals 137/221. -/
theorem cell18_arrivals :
    iter 137 1224320773906 = 1 ∧ iter 221 11018886965153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224320773906 ↔ P 11018886965153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1224320773906 = iter 220 11018886965153 := by
  decide +kernel
/-- Cell 28 at j = 4054: u = 409824419 + 4054*452984832 = 1836810333347, B = 1058002752007954, arrivals 196/299. -/
theorem cell28_arrivals :
    iter 196 1058002752007954 = 1 ∧ iter 299 9522024768071585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058002752007954 ↔ P 9522024768071585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1058002752007954 ≠ iter k 9522024768071585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4054: [2, 4, 7, 8, 9, 10, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18684946 ≠ iter k 168164513 ∧
    iter k 74734354 ≠ iter k 672609185 ∧
    iter k 597806866 ≠ iter k 5380261793 ∧
    iter k 1195814674 ≠ iter k 10762332065 ∧
    iter k 2391535378 ≠ iter k 21523818401 ∧
    iter k 4782386962 ≠ iter k 43041482657 ∧
    iter k 19133394706 ≠ iter k 172200552353 ∧
    iter k 38260207378 ≠ iter k 344341866401 ∧
    iter k 306082770706 ≠ iter k 2754744936353 ∧
    iter k 1058002752007954 ≠ iter k 9522024768071585 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4054
