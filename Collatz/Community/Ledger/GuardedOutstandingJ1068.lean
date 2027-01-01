set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1068.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1068, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1068 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1068.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1068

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










/-- Cell 0 at j = 1068: u = 0 + 1068*2 = 2136, B = 1230418, arrivals 57/198. -/
theorem cell0_arrivals :
    iter 57 1230418 = 1 ∧ iter 198 11073761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230418 ↔ P 11073761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1230418 ≠ iter k 11073761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1068: u = 1 + 1068*4 = 4273, B = 2461330, arrivals 107/172. -/
theorem cell1_arrivals :
    iter 107 2461330 = 1 ∧ iter 172 22151969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2461330 ↔ P 22151969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2461330 ≠ iter k 22151969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1068: u = 7 + 1068*8 = 8551, B = 4925458, arrivals 127/154. -/
theorem cell2_arrivals :
    iter 127 4925458 = 1 ∧ iter 154 44329121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4925458 ↔ P 44329121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4925458 ≠ iter k 44329121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1068: u = 11 + 1068*16 = 17099, B = 9849106, arrivals 136/128. -/
theorem cell3_arrivals :
    iter 136 9849106 = 1 ∧ iter 128 88641953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9849106 ↔ P 88641953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 9849106 = iter 135 88641953 := by
  decide +kernel
/-- Cell 4 at j = 1068: u = 19 + 1068*32 = 34195, B = 19696402, arrivals 202/202. -/
theorem cell4_arrivals :
    iter 202 19696402 = 1 ∧ iter 202 177267617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19696402 ↔ P 177267617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 222086. -/
theorem cell4_meet : iter 35 19696402 = iter 35 177267617 := by
  decide +kernel
/-- Cell 5 at j = 1068: u = 3 + 1068*64 = 68355, B = 39372562, arrivals 114/157. -/
theorem cell5_arrivals :
    iter 114 39372562 = 1 ∧ iter 157 354353057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39372562 ↔ P 354353057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39372562 ≠ iter k 354353057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1068: u = 99 + 1068*128 = 136803, B = 78798610, arrivals 66/66. -/
theorem cell6_arrivals :
    iter 66 78798610 = 1 ∧ iter 66 709187489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78798610 ↔ P 709187489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 6656141. -/
theorem cell6_meet : iter 21 78798610 = iter 21 709187489 := by
  decide +kernel
/-- Cell 7 at j = 1068: u = 35 + 1068*256 = 273443, B = 157503250, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 157503250 = 1 ∧ iter 140 1417529249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157503250 ↔ P 1417529249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15768110. -/
theorem cell7_meet : iter 16 157503250 = iter 16 1417529249 := by
  decide +kernel
/-- Cell 8 at j = 1068: u = 419 + 1068*512 = 547235, B = 315207442, arrivals 133/160. -/
theorem cell8_arrivals :
    iter 133 315207442 = 1 ∧ iter 160 2836866977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315207442 ↔ P 2836866977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 315207442 ≠ iter k 2836866977 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1068: u = 675 + 1068*1024 = 1094307, B = 630320914, arrivals 142/150. -/
theorem cell9_arrivals :
    iter 142 630320914 = 1 ∧ iter 150 5672888225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630320914 ↔ P 5672888225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 630320914 = iter 149 5672888225 := by
  decide +kernel
/-- Cell 10 at j = 1068: u = 163 + 1068*2048 = 2187427, B = 1259958034, arrivals 181/97. -/
theorem cell10_arrivals :
    iter 181 1259958034 = 1 ∧ iter 97 11339622305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259958034 ↔ P 11339622305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1259958034 = iter 180 11339622305 := by
  decide +kernel
/-- Cell 11 at j = 1068: u = 1187 + 1068*4096 = 4375715, B = 2520411922, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 2520411922 = 1 ∧ iter 120 22683707297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2520411922 ↔ P 22683707297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 7484762. -/
theorem cell11_meet : iter 29 2520411922 = iter 29 22683707297 := by
  decide +kernel
/-- Cell 12 at j = 1068: u = 7331 + 1068*8192 = 8756387, B = 5043678994, arrivals 121/183. -/
theorem cell12_arrivals :
    iter 121 5043678994 = 1 ∧ iter 183 45393110945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5043678994 ↔ P 45393110945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 5043678994 = iter 182 45393110945 := by
  decide +kernel
/-- Cell 13 at j = 1068: u = 3235 + 1068*16384 = 17501347, B = 10080775954, arrivals 165/222. -/
theorem cell13_arrivals :
    iter 165 10080775954 = 1 ∧ iter 222 90726983585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10080775954 ↔ P 90726983585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10080775954 ≠ iter k 90726983585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1068: u = 11427 + 1068*32768 = 35007651, B = 20164407058, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 20164407058 = 1 ∧ iter 185 181479663521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20164407058 ↔ P 181479663521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 101049851. -/
theorem cell14_meet : iter 33 20164407058 = iter 33 181479663521 := by
  decide +kernel
/-- Cell 16 at j = 1068: u = 27811 + 1068*131072 = 140012707, B = 80647319314, arrivals 298/168. -/
theorem cell16_arrivals :
    iter 298 80647319314 = 1 ∧ iter 168 725825873825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80647319314 ↔ P 725825873825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 297, value 2. -/
theorem cell16_meet : iter 297 80647319314 = iter 297 725825873825 := by
  decide +kernel
/-- Cell 17 at j = 1068: u = 224419 + 1068*262144 = 280194211, B = 161391865618, arrivals 169/280. -/
theorem cell17_arrivals :
    iter 169 161391865618 = 1 ∧ iter 280 1452526790561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161391865618 ↔ P 1452526790561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 161391865618 ≠ iter k 1452526790561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1068: u = 93347 + 1068*524288 = 560032931, B = 322578968338, arrivals 127/170. -/
theorem cell18_arrivals :
    iter 127 322578968338 = 1 ∧ iter 170 2903210715041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322578968338 ↔ P 2903210715041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 322578968338 ≠ iter k 2903210715041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1068: u = 409824419 + 1068*452984832 = 484197624995, B = 278897831997202, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 278897831997202 = 1 ∧ iter 164 2510080487974817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278897831997202 ↔ P 2510080487974817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 82916637617. -/
theorem cell28_meet : iter 45 278897831997202 = iter 45 2510080487974817 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1068: [0, 1, 2, 5, 8, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1230418 ≠ iter k 11073761 ∧
    iter k 2461330 ≠ iter k 22151969 ∧
    iter k 4925458 ≠ iter k 44329121 ∧
    iter k 39372562 ≠ iter k 354353057 ∧
    iter k 315207442 ≠ iter k 2836866977 ∧
    iter k 10080775954 ≠ iter k 90726983585 ∧
    iter k 161391865618 ≠ iter k 1452526790561 ∧
    iter k 322578968338 ≠ iter k 2903210715041 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1068
