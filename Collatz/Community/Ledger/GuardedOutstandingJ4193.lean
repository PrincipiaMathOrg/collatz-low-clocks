set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4193.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4193, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4193 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4193.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4193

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










/-- Cell 0 at j = 4193: u = 0 + 4193*2 = 8386, B = 4830418, arrivals 154/100. -/
theorem cell0_arrivals :
    iter 154 4830418 = 1 ∧ iter 100 43473761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4830418 ↔ P 43473761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 4830418 = iter 153 43473761 := by
  decide +kernel
/-- Cell 1 at j = 4193: u = 1 + 4193*4 = 16773, B = 9661330, arrivals 155/136. -/
theorem cell1_arrivals :
    iter 155 9661330 = 1 ∧ iter 136 86951969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9661330 ↔ P 86951969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9661330 ≠ iter k 86951969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4193: u = 7 + 4193*8 = 33551, B = 19325458, arrivals 156/102. -/
theorem cell2_arrivals :
    iter 156 19325458 = 1 ∧ iter 102 173929121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19325458 ↔ P 173929121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 19325458 = iter 155 173929121 := by
  decide +kernel
/-- Cell 3 at j = 4193: u = 11 + 4193*16 = 67099, B = 38649106, arrivals 157/138. -/
theorem cell3_arrivals :
    iter 157 38649106 = 1 ∧ iter 138 347841953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38649106 ↔ P 347841953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38649106 ≠ iter k 347841953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4193: u = 19 + 4193*32 = 134195, B = 77296402, arrivals 139/158. -/
theorem cell4_arrivals :
    iter 139 77296402 = 1 ∧ iter 158 695667617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77296402 ↔ P 695667617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77296402 ≠ iter k 695667617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4193: u = 3 + 4193*64 = 268355, B = 154572562, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 154572562 = 1 ∧ iter 159 1391153057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154572562 ↔ P 1391153057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 7344443. -/
theorem cell5_meet : iter 25 154572562 = iter 25 1391153057 := by
  decide +kernel
/-- Cell 6 at j = 4193: u = 99 + 4193*128 = 536803, B = 309198610, arrivals 198/198. -/
theorem cell6_arrivals :
    iter 198 309198610 = 1 ∧ iter 198 2782787489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309198610 ↔ P 2782787489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 1549487. -/
theorem cell6_meet : iter 33 309198610 = iter 33 2782787489 := by
  decide +kernel
/-- Cell 7 at j = 4193: u = 35 + 4193*256 = 1073443, B = 618303250, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 618303250 = 1 ∧ iter 142 5564729249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618303250 ↔ P 5564729249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 92850212. -/
theorem cell7_meet : iter 17 618303250 = iter 17 5564729249 := by
  decide +kernel
/-- Cell 8 at j = 4193: u = 419 + 4193*512 = 2147235, B = 1236807442, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 1236807442 = 1 ∧ iter 162 11131266977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236807442 ↔ P 11131266977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 33056057. -/
theorem cell8_meet : iter 29 1236807442 = iter 29 11131266977 := by
  decide +kernel
/-- Cell 9 at j = 4193: u = 675 + 4193*1024 = 4294307, B = 2473520914, arrivals 171/171. -/
theorem cell9_arrivals :
    iter 171 2473520914 = 1 ∧ iter 171 22261688225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2473520914 ↔ P 22261688225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 156704240. -/
theorem cell9_meet : iter 23 2473520914 = iter 23 22261688225 := by
  decide +kernel
/-- Cell 10 at j = 4193: u = 163 + 4193*2048 = 8587427, B = 4946358034, arrivals 164/126. -/
theorem cell10_arrivals :
    iter 164 4946358034 = 1 ∧ iter 126 44517222305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4946358034 ↔ P 44517222305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 4946358034 = iter 163 44517222305 := by
  decide +kernel
/-- Cell 11 at j = 4193: u = 1187 + 4193*4096 = 17175715, B = 9893211922, arrivals 222/146. -/
theorem cell11_arrivals :
    iter 222 9893211922 = 1 ∧ iter 146 89038907297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9893211922 ↔ P 89038907297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9893211922 = iter 221 89038907297 := by
  decide +kernel
/-- Cell 12 at j = 4193: u = 7331 + 4193*8192 = 34356387, B = 19789278994, arrivals 147/177. -/
theorem cell12_arrivals :
    iter 147 19789278994 = 1 ∧ iter 177 178103510945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19789278994 ↔ P 178103510945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 19789278994 = iter 176 178103510945 := by
  decide +kernel
/-- Cell 13 at j = 4193: u = 3235 + 4193*16384 = 68701347, B = 39571975954, arrivals 167/148. -/
theorem cell13_arrivals :
    iter 167 39571975954 = 1 ∧ iter 148 356147783585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39571975954 ↔ P 356147783585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39571975954 ≠ iter k 356147783585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4193: u = 11427 + 4193*32768 = 137407651, B = 79146807058, arrivals 168/225. -/
theorem cell14_arrivals :
    iter 168 79146807058 = 1 ∧ iter 225 712321263521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79146807058 ↔ P 712321263521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79146807058 ≠ iter k 712321263521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4193: u = 27811 + 4193*131072 = 549612707, B = 316576919314, arrivals 170/216. -/
theorem cell16_arrivals :
    iter 170 316576919314 = 1 ∧ iter 216 2849192273825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316576919314 ↔ P 2849192273825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 215, value 2. -/
theorem cell16_meet : iter 215 316576919314 = iter 215 2849192273825 := by
  decide +kernel
/-- Cell 17 at j = 4193: u = 224419 + 4193*262144 = 1099394211, B = 633251065618, arrivals 228/217. -/
theorem cell17_arrivals :
    iter 228 633251065618 = 1 ∧ iter 217 5699259590561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633251065618 ↔ P 5699259590561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 633251065618 ≠ iter k 5699259590561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4193: u = 93347 + 4193*524288 = 2198432931, B = 1266297368338, arrivals 134/202. -/
theorem cell18_arrivals :
    iter 134 1266297368338 = 1 ∧ iter 202 11396676315041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266297368338 ↔ P 11396676315041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1266297368338 = iter 201 11396676315041 := by
  decide +kernel
/-- Cell 28 at j = 4193: u = 409824419 + 4193*452984832 = 1899775224995, B = 1094270529597202, arrivals 185/234. -/
theorem cell28_arrivals :
    iter 185 1094270529597202 = 1 ∧ iter 234 9848434766374817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094270529597202 ↔ P 9848434766374817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1094270529597202 ≠ iter k 9848434766374817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4193: [1, 3, 4, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9661330 ≠ iter k 86951969 ∧
    iter k 38649106 ≠ iter k 347841953 ∧
    iter k 77296402 ≠ iter k 695667617 ∧
    iter k 39571975954 ≠ iter k 356147783585 ∧
    iter k 79146807058 ≠ iter k 712321263521 ∧
    iter k 633251065618 ≠ iter k 5699259590561 ∧
    iter k 1094270529597202 ≠ iter k 9848434766374817 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4193
