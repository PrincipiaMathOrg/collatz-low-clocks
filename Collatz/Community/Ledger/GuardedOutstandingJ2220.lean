set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2220.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2220, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2220 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2220.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2220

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










/-- Cell 0 at j = 2220: u = 0 + 2220*2 = 4440, B = 2557522, arrivals 134/180. -/
theorem cell0_arrivals :
    iter 134 2557522 = 1 ∧ iter 180 23017697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2557522 ↔ P 23017697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 2557522 = iter 179 23017697 := by
  decide +kernel
/-- Cell 1 at j = 2220: u = 1 + 2220*4 = 8881, B = 5115538, arrivals 143/154. -/
theorem cell1_arrivals :
    iter 143 5115538 = 1 ∧ iter 154 46039841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5115538 ↔ P 46039841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5115538 ≠ iter k 46039841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2220: u = 7 + 2220*8 = 17767, B = 10233874, arrivals 55/182. -/
theorem cell2_arrivals :
    iter 55 10233874 = 1 ∧ iter 182 92104865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10233874 ↔ P 92104865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10233874 ≠ iter k 92104865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2220: u = 11 + 2220*16 = 35531, B = 20465938, arrivals 183/183. -/
theorem cell3_arrivals :
    iter 183 20465938 = 1 ∧ iter 183 184193441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20465938 ↔ P 184193441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 111017. -/
theorem cell3_meet : iter 63 20465938 = iter 63 184193441 := by
  decide +kernel
/-- Cell 4 at j = 2220: u = 19 + 2220*32 = 71059, B = 40930066, arrivals 81/81. -/
theorem cell4_arrivals :
    iter 81 40930066 = 1 ∧ iter 81 368370593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40930066 ↔ P 368370593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 864344. -/
theorem cell4_meet : iter 23 40930066 = iter 23 368370593 := by
  decide +kernel
/-- Cell 5 at j = 2220: u = 3 + 2220*64 = 142083, B = 81839890, arrivals 120/139. -/
theorem cell5_arrivals :
    iter 120 81839890 = 1 ∧ iter 139 736559009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81839890 ↔ P 736559009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81839890 ≠ iter k 736559009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2220: u = 99 + 2220*128 = 284259, B = 163733266, arrivals 167/148. -/
theorem cell6_arrivals :
    iter 167 163733266 = 1 ∧ iter 148 1473599393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163733266 ↔ P 1473599393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 163733266 ≠ iter k 1473599393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2220: u = 35 + 2220*256 = 568355, B = 327372562, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 327372562 = 1 ∧ iter 141 2946353057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327372562 ↔ P 2946353057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32774222. -/
theorem cell7_meet : iter 16 327372562 = iter 16 2946353057 := by
  decide +kernel
/-- Cell 8 at j = 2220: u = 419 + 2220*512 = 1137059, B = 654946066, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 654946066 = 1 ∧ iter 150 5894514593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654946066 ↔ P 5894514593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 23105. -/
theorem cell8_meet : iter 56 654946066 = iter 56 5894514593 := by
  decide +kernel
/-- Cell 9 at j = 2220: u = 675 + 2220*1024 = 2273955, B = 1309798162, arrivals 143/189. -/
theorem cell9_arrivals :
    iter 143 1309798162 = 1 ∧ iter 189 11788183457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1309798162 ↔ P 11788183457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1309798162 = iter 188 11788183457 := by
  decide +kernel
/-- Cell 10 at j = 2220: u = 163 + 2220*2048 = 4546723, B = 2618912530, arrivals 125/209. -/
theorem cell10_arrivals :
    iter 125 2618912530 = 1 ∧ iter 209 23570212769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2618912530 ↔ P 23570212769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2618912530 = iter 208 23570212769 := by
  decide +kernel
/-- Cell 11 at j = 2220: u = 1187 + 2220*4096 = 9094307, B = 5238320914, arrivals 283/99. -/
theorem cell11_arrivals :
    iter 283 5238320914 = 1 ∧ iter 99 47144888225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5238320914 ↔ P 47144888225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 282, value 2. -/
theorem cell11_meet : iter 282 5238320914 = iter 282 47144888225 := by
  decide +kernel
/-- Cell 12 at j = 2220: u = 7331 + 2220*8192 = 18193571, B = 10479496978, arrivals 192/192. -/
theorem cell12_arrivals :
    iter 192 10479496978 = 1 ∧ iter 192 94315472801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10479496978 ↔ P 94315472801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 182. -/
theorem cell12_meet : iter 132 10479496978 = iter 132 94315472801 := by
  decide +kernel
/-- Cell 13 at j = 2220: u = 3235 + 2220*16384 = 36375715, B = 20952411922, arrivals 128/239. -/
theorem cell13_arrivals :
    iter 128 20952411922 = 1 ∧ iter 239 188571707297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20952411922 ↔ P 188571707297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20952411922 ≠ iter k 188571707297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2220: u = 11427 + 2220*32768 = 72756387, B = 41907678994, arrivals 151/156. -/
theorem cell14_arrivals :
    iter 151 41907678994 = 1 ∧ iter 156 377169110945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41907678994 ↔ P 377169110945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41907678994 ≠ iter k 377169110945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2220: u = 27811 + 2220*131072 = 291007651, B = 167620407058, arrivals 131/215. -/
theorem cell16_arrivals :
    iter 131 167620407058 = 1 ∧ iter 215 1508583663521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167620407058 ↔ P 1508583663521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 167620407058 = iter 214 1508583663521 := by
  decide +kernel
/-- Cell 17 at j = 2220: u = 224419 + 2220*262144 = 582184099, B = 335338041106, arrivals 159/154. -/
theorem cell17_arrivals :
    iter 159 335338041106 = 1 ∧ iter 154 3018042369953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335338041106 ↔ P 3018042369953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 335338041106 ≠ iter k 3018042369953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2220: u = 93347 + 2220*524288 = 1164012707, B = 670471319314, arrivals 217/263. -/
theorem cell18_arrivals :
    iter 217 670471319314 = 1 ∧ iter 263 6034241873825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670471319314 ↔ P 6034241873825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 670471319314 = iter 262 6034241873825 := by
  decide +kernel
/-- Cell 28 at j = 2220: u = 409824419 + 2220*452984832 = 1006036151459, B = 579476823240466, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 579476823240466 = 1 ∧ iter 230 5215291409164193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579476823240466 ↔ P 5215291409164193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 151, value 4574. -/
theorem cell28_meet : iter 151 579476823240466 = iter 151 5215291409164193 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2220: [1, 2, 5, 6, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5115538 ≠ iter k 46039841 ∧
    iter k 10233874 ≠ iter k 92104865 ∧
    iter k 81839890 ≠ iter k 736559009 ∧
    iter k 163733266 ≠ iter k 1473599393 ∧
    iter k 20952411922 ≠ iter k 188571707297 ∧
    iter k 41907678994 ≠ iter k 377169110945 ∧
    iter k 335338041106 ≠ iter k 3018042369953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2220
