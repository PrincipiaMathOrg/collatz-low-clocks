set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2490.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2490, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2490 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2490.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2490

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










/-- Cell 0 at j = 2490: u = 0 + 2490*2 = 4980, B = 2868562, arrivals 223/93. -/
theorem cell0_arrivals :
    iter 223 2868562 = 1 ∧ iter 93 25817057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2868562 ↔ P 25817057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 222, value 2. -/
theorem cell0_meet : iter 222 2868562 = iter 222 25817057 := by
  decide +kernel
/-- Cell 1 at j = 2490: u = 1 + 2490*4 = 9961, B = 5737618, arrivals 59/59. -/
theorem cell1_arrivals :
    iter 59 5737618 = 1 ∧ iter 59 51638561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5737618 ↔ P 51638561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 230024. -/
theorem cell1_meet : iter 30 5737618 = iter 30 51638561 := by
  decide +kernel
/-- Cell 2 at j = 2490: u = 7 + 2490*8 = 19927, B = 11478034, arrivals 60/160. -/
theorem cell2_arrivals :
    iter 60 11478034 = 1 ∧ iter 160 103302305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11478034 ↔ P 103302305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 11478034 = iter 159 103302305 := by
  decide +kernel
/-- Cell 3 at j = 2490: u = 11 + 2490*16 = 39851, B = 22954258, arrivals 123/123. -/
theorem cell3_arrivals :
    iter 123 22954258 = 1 ∧ iter 123 206588321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22954258 ↔ P 206588321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 1973. -/
theorem cell3_meet : iter 88 22954258 = iter 88 206588321 := by
  decide +kernel
/-- Cell 4 at j = 2490: u = 19 + 2490*32 = 79699, B = 45906706, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 45906706 = 1 ∧ iter 86 413160353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45906706 ↔ P 413160353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 51, value 641. -/
theorem cell4_meet : iter 51 45906706 = iter 51 413160353 := by
  decide +kernel
/-- Cell 5 at j = 2490: u = 3 + 2490*64 = 159363, B = 91793170, arrivals 63/63. -/
theorem cell5_arrivals :
    iter 63 91793170 = 1 ∧ iter 63 826138529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91793170 ↔ P 826138529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 1226675. -/
theorem cell5_meet : iter 30 91793170 = iter 30 826138529 := by
  decide +kernel
/-- Cell 6 at j = 2490: u = 99 + 2490*128 = 318819, B = 183639826, arrivals 64/202. -/
theorem cell6_arrivals :
    iter 64 183639826 = 1 ∧ iter 202 1652758433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183639826 ↔ P 1652758433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 183639826 = iter 201 1652758433 := by
  decide +kernel
/-- Cell 7 at j = 2490: u = 35 + 2490*256 = 637475, B = 367185682, arrivals 249/230. -/
theorem cell7_arrivals :
    iter 249 367185682 = 1 ∧ iter 230 3304671137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367185682 ↔ P 3304671137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 367185682 ≠ iter k 3304671137 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2490: u = 419 + 2490*512 = 1275299, B = 734572306, arrivals 288/128. -/
theorem cell8_arrivals :
    iter 288 734572306 = 1 ∧ iter 128 6611150753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734572306 ↔ P 6611150753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 287, value 2. -/
theorem cell8_meet : iter 287 734572306 = iter 287 6611150753 := by
  decide +kernel
/-- Cell 9 at j = 2490: u = 675 + 2490*1024 = 2550435, B = 1469050642, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1469050642 = 1 ∧ iter 102 13221455777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1469050642 ↔ P 13221455777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 98381. -/
theorem cell9_meet : iter 63 1469050642 = iter 63 13221455777 := by
  decide +kernel
/-- Cell 10 at j = 2490: u = 163 + 2490*2048 = 5099683, B = 2937417490, arrivals 233/130. -/
theorem cell10_arrivals :
    iter 233 2937417490 = 1 ∧ iter 130 26436757409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2937417490 ↔ P 26436757409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2937417490 ≠ iter k 26436757409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2490: u = 1187 + 2490*4096 = 10200227, B = 5875330834, arrivals 207/169. -/
theorem cell11_arrivals :
    iter 207 5875330834 = 1 ∧ iter 169 52877977505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5875330834 ↔ P 52877977505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5875330834 = iter 206 52877977505 := by
  decide +kernel
/-- Cell 12 at j = 2490: u = 7331 + 2490*8192 = 20405411, B = 11753516818, arrivals 162/254. -/
theorem cell12_arrivals :
    iter 162 11753516818 = 1 ∧ iter 254 105781651361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11753516818 ↔ P 105781651361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 253, value 2. -/
theorem cell12_meet : iter 253 11753516818 = iter 253 105781651361 := by
  decide +kernel
/-- Cell 13 at j = 2490: u = 3235 + 2490*16384 = 40799395, B = 23500451602, arrivals 209/255. -/
theorem cell13_arrivals :
    iter 209 23500451602 = 1 ∧ iter 255 211504064417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23500451602 ↔ P 211504064417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 254, value 2. -/
theorem cell13_meet : iter 254 23500451602 = iter 254 211504064417 := by
  decide +kernel
/-- Cell 14 at j = 2490: u = 11427 + 2490*32768 = 81603747, B = 47003758354, arrivals 72/145. -/
theorem cell14_arrivals :
    iter 72 47003758354 = 1 ∧ iter 145 423033825185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47003758354 ↔ P 423033825185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47003758354 ≠ iter k 423033825185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2490: u = 27811 + 2490*131072 = 326397091, B = 188004724498, arrivals 136/155. -/
theorem cell16_arrivals :
    iter 136 188004724498 = 1 ∧ iter 155 1692042520481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188004724498 ↔ P 1692042520481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 188004724498 ≠ iter k 1692042520481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2490: u = 224419 + 2490*262144 = 652962979, B = 376106675986, arrivals 137/221. -/
theorem cell17_arrivals :
    iter 137 376106675986 = 1 ∧ iter 221 3384960083873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376106675986 ↔ P 3384960083873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 376106675986 = iter 220 3384960083873 := by
  decide +kernel
/-- Cell 18 at j = 2490: u = 93347 + 2490*524288 = 1305570467, B = 752008589074, arrivals 138/214. -/
theorem cell18_arrivals :
    iter 138 752008589074 = 1 ∧ iter 214 6768077301665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752008589074 ↔ P 6768077301665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 752008589074 = iter 213 6768077301665 := by
  decide +kernel
/-- Cell 28 at j = 2490: u = 409824419 + 2490*452984832 = 1128342056099, B = 649925024313106, arrivals 246/189. -/
theorem cell28_arrivals :
    iter 246 649925024313106 = 1 ∧ iter 189 5849325218817953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649925024313106 ↔ P 5849325218817953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 649925024313106 ≠ iter k 5849325218817953 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2490: [7, 10, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 367185682 ≠ iter k 3304671137 ∧
    iter k 2937417490 ≠ iter k 26436757409 ∧
    iter k 47003758354 ≠ iter k 423033825185 ∧
    iter k 188004724498 ≠ iter k 1692042520481 ∧
    iter k 649925024313106 ≠ iter k 5849325218817953 :=
  ⟨cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2490
