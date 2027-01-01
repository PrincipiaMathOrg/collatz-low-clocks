set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3653.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3653, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3653 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3653.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3653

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










/-- Cell 0 at j = 3653: u = 0 + 3653*2 = 7306, B = 4208338, arrivals 65/65. -/
theorem cell0_arrivals :
    iter 65 4208338 = 1 ∧ iter 65 37875041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4208338 ↔ P 37875041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 399917. -/
theorem cell0_meet : iter 24 4208338 = iter 24 37875041 := by
  decide +kernel
/-- Cell 1 at j = 3653: u = 1 + 3653*4 = 14613, B = 8417170, arrivals 131/88. -/
theorem cell1_arrivals :
    iter 131 8417170 = 1 ∧ iter 88 75754529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8417170 ↔ P 75754529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8417170 ≠ iter k 75754529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3653: u = 7 + 3653*8 = 29231, B = 16837138, arrivals 197/189. -/
theorem cell2_arrivals :
    iter 197 16837138 = 1 ∧ iter 189 151534241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16837138 ↔ P 151534241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 16837138 = iter 196 151534241 := by
  decide +kernel
/-- Cell 3 at j = 3653: u = 11 + 3653*16 = 58459, B = 33672466, arrivals 122/114. -/
theorem cell3_arrivals :
    iter 122 33672466 = 1 ∧ iter 114 303052193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33672466 ↔ P 303052193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 33672466 = iter 121 303052193 := by
  decide +kernel
/-- Cell 4 at j = 3653: u = 19 + 3653*32 = 116915, B = 67343122, arrivals 123/161. -/
theorem cell4_arrivals :
    iter 123 67343122 = 1 ∧ iter 161 606088097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67343122 ↔ P 606088097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 67343122 = iter 160 606088097 := by
  decide +kernel
/-- Cell 5 at j = 3653: u = 3 + 3653*64 = 233795, B = 134666002, arrivals 127/173. -/
theorem cell5_arrivals :
    iter 127 134666002 = 1 ∧ iter 173 1211994017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134666002 ↔ P 1211994017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 134666002 = iter 172 1211994017 := by
  decide +kernel
/-- Cell 6 at j = 3653: u = 99 + 3653*128 = 467683, B = 269385490, arrivals 117/177. -/
theorem cell6_arrivals :
    iter 117 269385490 = 1 ∧ iter 177 2424469409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269385490 ↔ P 2424469409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 269385490 = iter 176 2424469409 := by
  decide +kernel
/-- Cell 7 at j = 3653: u = 35 + 3653*256 = 935203, B = 538677010, arrivals 175/129. -/
theorem cell7_arrivals :
    iter 175 538677010 = 1 ∧ iter 129 4848093089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538677010 ↔ P 4848093089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 538677010 = iter 174 4848093089 := by
  decide +kernel
/-- Cell 8 at j = 3653: u = 419 + 3653*512 = 1870755, B = 1077554962, arrivals 95/184. -/
theorem cell8_arrivals :
    iter 95 1077554962 = 1 ∧ iter 184 9697994657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077554962 ↔ P 9697994657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1077554962 ≠ iter k 9697994657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3653: u = 675 + 3653*1024 = 3741347, B = 2155015954, arrivals 158/204. -/
theorem cell9_arrivals :
    iter 158 2155015954 = 1 ∧ iter 204 19395143585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2155015954 ↔ P 19395143585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 2155015954 = iter 203 19395143585 := by
  decide +kernel
/-- Cell 10 at j = 3653: u = 163 + 3653*2048 = 7481507, B = 4309348114, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4309348114 = 1 ∧ iter 148 38784133025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4309348114 ↔ P 38784133025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 70, value 1643609. -/
theorem cell10_meet : iter 70 4309348114 = iter 70 38784133025 := by
  decide +kernel
/-- Cell 11 at j = 3653: u = 1187 + 3653*4096 = 14963875, B = 8619192082, arrivals 141/187. -/
theorem cell11_arrivals :
    iter 141 8619192082 = 1 ∧ iter 187 77572728737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8619192082 ↔ P 77572728737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8619192082 = iter 186 77572728737 := by
  decide +kernel
/-- Cell 12 at j = 3653: u = 7331 + 3653*8192 = 29932707, B = 17241239314, arrivals 161/183. -/
theorem cell12_arrivals :
    iter 161 17241239314 = 1 ∧ iter 183 155171153825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17241239314 ↔ P 155171153825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 17241239314 = iter 182 155171153825 := by
  decide +kernel
/-- Cell 13 at j = 3653: u = 3235 + 3653*16384 = 59853987, B = 34475896594, arrivals 273/216. -/
theorem cell13_arrivals :
    iter 273 34475896594 = 1 ∧ iter 216 310283069345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34475896594 ↔ P 310283069345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34475896594 ≠ iter k 310283069345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3653: u = 11427 + 3653*32768 = 119712931, B = 68954648338, arrivals 274/217. -/
theorem cell14_arrivals :
    iter 274 68954648338 = 1 ∧ iter 217 620591835041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68954648338 ↔ P 620591835041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68954648338 ≠ iter k 620591835041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3653: u = 27811 + 3653*131072 = 478833827, B = 275808284434, arrivals 103/276. -/
theorem cell16_arrivals :
    iter 103 275808284434 = 1 ∧ iter 276 2482274559905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275808284434 ↔ P 2482274559905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 275808284434 ≠ iter k 2482274559905 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3653: u = 224419 + 3653*262144 = 957836451, B = 551713795858, arrivals 166/204. -/
theorem cell17_arrivals :
    iter 166 551713795858 = 1 ∧ iter 204 4965424162721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551713795858 ↔ P 4965424162721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 551713795858 = iter 203 4965424162721 := by
  decide +kernel
/-- Cell 18 at j = 3653: u = 93347 + 3653*524288 = 1915317411, B = 1103222828818, arrivals 167/213. -/
theorem cell18_arrivals :
    iter 167 1103222828818 = 1 ∧ iter 213 9929005459361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103222828818 ↔ P 9929005459361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1103222828818 = iter 212 9929005459361 := by
  decide +kernel
/-- Cell 28 at j = 3653: u = 409824419 + 3653*452984832 = 1655163415715, B = 953374127451922, arrivals 248/134. -/
theorem cell28_arrivals :
    iter 248 953374127451922 = 1 ∧ iter 134 8580367147067297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953374127451922 ↔ P 8580367147067297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 953374127451922 = iter 247 8580367147067297 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3653: [1, 8, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8417170 ≠ iter k 75754529 ∧
    iter k 1077554962 ≠ iter k 9697994657 ∧
    iter k 34475896594 ≠ iter k 310283069345 ∧
    iter k 68954648338 ≠ iter k 620591835041 ∧
    iter k 275808284434 ≠ iter k 2482274559905 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3653
