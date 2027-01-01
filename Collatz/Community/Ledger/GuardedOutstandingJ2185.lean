set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2185.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2185, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2185 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2185.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2185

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










/-- Cell 0 at j = 2185: u = 0 + 2185*2 = 4370, B = 2517202, arrivals 77/180. -/
theorem cell0_arrivals :
    iter 77 2517202 = 1 ∧ iter 180 22654817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2517202 ↔ P 22654817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2517202 ≠ iter k 22654817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2185: u = 1 + 2185*4 = 8741, B = 5034898, arrivals 135/143. -/
theorem cell1_arrivals :
    iter 135 5034898 = 1 ∧ iter 143 45314081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5034898 ↔ P 45314081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5034898 = iter 142 45314081 := by
  decide +kernel
/-- Cell 2 at j = 2185: u = 7 + 2185*8 = 17487, B = 10072594, arrivals 98/79. -/
theorem cell2_arrivals :
    iter 98 10072594 = 1 ∧ iter 79 90653345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10072594 ↔ P 90653345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10072594 ≠ iter k 90653345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2185: u = 11 + 2185*16 = 34971, B = 20143378, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 20143378 = 1 ∧ iter 164 181290401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20143378 ↔ P 181290401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 3403034. -/
theorem cell3_meet : iter 20 20143378 = iter 20 181290401 := by
  decide +kernel
/-- Cell 4 at j = 2185: u = 19 + 2185*32 = 69939, B = 40284946, arrivals 138/146. -/
theorem cell4_arrivals :
    iter 138 40284946 = 1 ∧ iter 146 362564513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40284946 ↔ P 362564513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 40284946 = iter 145 362564513 := by
  decide +kernel
/-- Cell 5 at j = 2185: u = 3 + 2185*64 = 139843, B = 80549650, arrivals 185/82. -/
theorem cell5_arrivals :
    iter 185 80549650 = 1 ∧ iter 82 724946849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80549650 ↔ P 724946849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80549650 ≠ iter k 724946849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2185: u = 99 + 2185*128 = 279779, B = 161152786, arrivals 167/83. -/
theorem cell6_arrivals :
    iter 167 161152786 = 1 ∧ iter 83 1450375073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161152786 ↔ P 1450375073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 161152786 = iter 166 1450375073 := by
  decide +kernel
/-- Cell 7 at j = 2185: u = 35 + 2185*256 = 559395, B = 322211602, arrivals 187/187. -/
theorem cell7_arrivals :
    iter 187 322211602 = 1 ∧ iter 187 2899904417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322211602 ↔ P 2899904417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 48386315. -/
theorem cell7_meet : iter 17 322211602 = iter 17 2899904417 := by
  decide +kernel
/-- Cell 8 at j = 2185: u = 419 + 2185*512 = 1119139, B = 644624146, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 644624146 = 1 ∧ iter 169 5801617313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644624146 ↔ P 5801617313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 36301052. -/
theorem cell8_meet : iter 20 644624146 = iter 20 5801617313 := by
  decide +kernel
/-- Cell 9 at j = 2185: u = 675 + 2185*1024 = 2238115, B = 1289154322, arrivals 189/189. -/
theorem cell9_arrivals :
    iter 189 1289154322 = 1 ∧ iter 189 11602388897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1289154322 ↔ P 11602388897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 36298406. -/
theorem cell9_meet : iter 21 1289154322 = iter 21 11602388897 := by
  decide +kernel
/-- Cell 10 at j = 2185: u = 163 + 2185*2048 = 4475043, B = 2577624850, arrivals 87/236. -/
theorem cell10_arrivals :
    iter 87 2577624850 = 1 ∧ iter 236 23198623649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2577624850 ↔ P 23198623649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2577624850 ≠ iter k 23198623649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2185: u = 1187 + 2185*4096 = 8950947, B = 5155745554, arrivals 153/88. -/
theorem cell11_arrivals :
    iter 153 5155745554 = 1 ∧ iter 88 46401709985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5155745554 ↔ P 46401709985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5155745554 ≠ iter k 46401709985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2185: u = 7331 + 2185*8192 = 17906851, B = 10314346258, arrivals 173/173. -/
theorem cell12_arrivals :
    iter 173 10314346258 = 1 ∧ iter 173 92829116321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10314346258 ↔ P 92829116321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 64757. -/
theorem cell12_meet : iter 68 10314346258 = iter 68 92829116321 := by
  decide +kernel
/-- Cell 13 at j = 2185: u = 3235 + 2185*16384 = 35802275, B = 20622110482, arrivals 239/117. -/
theorem cell13_arrivals :
    iter 239 20622110482 = 1 ∧ iter 117 185598994337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20622110482 ↔ P 185598994337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 238, value 2. -/
theorem cell13_meet : iter 238 20622110482 = iter 238 185598994337 := by
  decide +kernel
/-- Cell 14 at j = 2185: u = 11427 + 2185*32768 = 71609507, B = 41247076114, arrivals 232/194. -/
theorem cell14_arrivals :
    iter 232 41247076114 = 1 ∧ iter 194 371223685025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41247076114 ↔ P 371223685025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 231, value 2. -/
theorem cell14_meet : iter 231 41247076114 = iter 231 371223685025 := by
  decide +kernel
/-- Cell 16 at j = 2185: u = 27811 + 2185*131072 = 286420131, B = 164977995538, arrivals 196/234. -/
theorem cell16_arrivals :
    iter 196 164977995538 = 1 ∧ iter 234 1484801959841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164977995538 ↔ P 1484801959841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 164977995538 = iter 233 1484801959841 := by
  decide +kernel
/-- Cell 17 at j = 2185: u = 224419 + 2185*262144 = 573009059, B = 330053218066, arrivals 178/243. -/
theorem cell17_arrivals :
    iter 178 330053218066 = 1 ∧ iter 243 2970478962593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330053218066 ↔ P 2970478962593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 330053218066 ≠ iter k 2970478962593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2185: u = 93347 + 2185*524288 = 1145662627, B = 659901673234, arrivals 125/301. -/
theorem cell18_arrivals :
    iter 125 659901673234 = 1 ∧ iter 301 5939115059105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659901673234 ↔ P 5939115059105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 300, value 2. -/
theorem cell18_meet : iter 300 659901673234 = iter 300 5939115059105 := by
  decide +kernel
/-- Cell 28 at j = 2185: u = 409824419 + 2185*452984832 = 990181682339, B = 570344649027346, arrivals 279/279. -/
theorem cell28_arrivals :
    iter 279 570344649027346 = 1 ∧ iter 279 5133101841246113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570344649027346 ↔ P 5133101841246113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 267953149676. -/
theorem cell28_meet : iter 38 570344649027346 = iter 38 5133101841246113 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2185: [0, 2, 5, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2517202 ≠ iter k 22654817 ∧
    iter k 10072594 ≠ iter k 90653345 ∧
    iter k 80549650 ≠ iter k 724946849 ∧
    iter k 2577624850 ≠ iter k 23198623649 ∧
    iter k 5155745554 ≠ iter k 46401709985 ∧
    iter k 330053218066 ≠ iter k 2970478962593 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2185
