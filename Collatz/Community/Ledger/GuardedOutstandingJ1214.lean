set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1214.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1214, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1214 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1214.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1214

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










/-- Cell 0 at j = 1214: u = 0 + 1214*2 = 2428, B = 1398610, arrivals 195/195. -/
theorem cell0_arrivals :
    iter 195 1398610 = 1 ∧ iter 195 12587489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1398610 ↔ P 12587489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 59879. -/
theorem cell0_meet : iter 41 1398610 = iter 41 12587489 := by
  decide +kernel
/-- Cell 1 at j = 1214: u = 1 + 1214*4 = 4857, B = 2797714, arrivals 150/74. -/
theorem cell1_arrivals :
    iter 150 2797714 = 1 ∧ iter 74 25179425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2797714 ↔ P 25179425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 2797714 = iter 149 25179425 := by
  decide +kernel
/-- Cell 2 at j = 1214: u = 7 + 1214*8 = 9719, B = 5598226, arrivals 178/105. -/
theorem cell2_arrivals :
    iter 178 5598226 = 1 ∧ iter 105 50384033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5598226 ↔ P 50384033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5598226 ≠ iter k 50384033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1214: u = 11 + 1214*16 = 19435, B = 11194642, arrivals 76/179. -/
theorem cell3_arrivals :
    iter 76 11194642 = 1 ∧ iter 179 100751777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11194642 ↔ P 100751777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11194642 ≠ iter k 100751777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1214: u = 19 + 1214*32 = 38867, B = 22387474, arrivals 77/126. -/
theorem cell4_arrivals :
    iter 77 22387474 = 1 ∧ iter 126 201487265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22387474 ↔ P 201487265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22387474 ≠ iter k 201487265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1214: u = 3 + 1214*64 = 77699, B = 44754706, arrivals 176/200. -/
theorem cell5_arrivals :
    iter 176 44754706 = 1 ∧ iter 200 402792353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44754706 ↔ P 402792353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 44754706 = iter 199 402792353 := by
  decide +kernel
/-- Cell 6 at j = 1214: u = 99 + 1214*128 = 155491, B = 89562898, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 89562898 = 1 ∧ iter 182 806066081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89562898 ↔ P 806066081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 1595828. -/
theorem cell6_meet : iter 28 89562898 = iter 28 806066081 := by
  decide +kernel
/-- Cell 7 at j = 1214: u = 35 + 1214*256 = 310819, B = 179031826, arrivals 118/178. -/
theorem cell7_arrivals :
    iter 118 179031826 = 1 ∧ iter 178 1611286433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179031826 ↔ P 1611286433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 179031826 = iter 177 1611286433 := by
  decide +kernel
/-- Cell 8 at j = 1214: u = 419 + 1214*512 = 621987, B = 358264594, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 358264594 = 1 ∧ iter 138 3224381345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358264594 ↔ P 3224381345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 40350278. -/
theorem cell8_meet : iter 19 358264594 = iter 19 3224381345 := by
  decide +kernel
/-- Cell 9 at j = 1214: u = 675 + 1214*1024 = 1243811, B = 716435218, arrivals 112/139. -/
theorem cell9_arrivals :
    iter 112 716435218 = 1 ∧ iter 139 6447916961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716435218 ↔ P 6447916961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 716435218 ≠ iter k 6447916961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1214: u = 163 + 1214*2048 = 2486435, B = 1432186642, arrivals 205/167. -/
theorem cell10_arrivals :
    iter 205 1432186642 = 1 ∧ iter 167 12889679777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1432186642 ↔ P 12889679777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 1432186642 = iter 204 12889679777 := by
  decide +kernel
/-- Cell 11 at j = 1214: u = 1187 + 1214*4096 = 4973731, B = 2864869138, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 2864869138 = 1 ∧ iter 103 25783822241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2864869138 ↔ P 25783822241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 86140280. -/
theorem cell11_meet : iter 32 2864869138 = iter 32 25783822241 := by
  decide +kernel
/-- Cell 12 at j = 1214: u = 7331 + 1214*8192 = 9952419, B = 5732593426, arrivals 142/188. -/
theorem cell12_arrivals :
    iter 142 5732593426 = 1 ∧ iter 188 51593340833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5732593426 ↔ P 51593340833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5732593426 = iter 187 51593340833 := by
  decide +kernel
/-- Cell 13 at j = 1214: u = 3235 + 1214*16384 = 19893411, B = 11458604818, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 11458604818 = 1 ∧ iter 135 103127443361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11458604818 ↔ P 103127443361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 13812545. -/
theorem cell13_meet : iter 62 11458604818 = iter 62 103127443361 := by
  decide +kernel
/-- Cell 14 at j = 1214: u = 11427 + 1214*32768 = 39791779, B = 22920064786, arrivals 190/209. -/
theorem cell14_arrivals :
    iter 190 22920064786 = 1 ∧ iter 209 206280583073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22920064786 ↔ P 206280583073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22920064786 ≠ iter k 206280583073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1214: u = 27811 + 1214*131072 = 159149219, B = 91669950226, arrivals 173/192. -/
theorem cell16_arrivals :
    iter 173 91669950226 = 1 ∧ iter 192 825029552033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91669950226 ↔ P 825029552033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 91669950226 ≠ iter k 825029552033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1214: u = 224419 + 1214*262144 = 318467235, B = 183437127442, arrivals 166/212. -/
theorem cell17_arrivals :
    iter 166 183437127442 = 1 ∧ iter 212 1650934146977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183437127442 ↔ P 1650934146977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 183437127442 = iter 211 1650934146977 := by
  decide +kernel
/-- Cell 18 at j = 1214: u = 93347 + 1214*524288 = 636578979, B = 366669491986, arrivals 194/129. -/
theorem cell18_arrivals :
    iter 194 366669491986 = 1 ∧ iter 129 3300025427873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366669491986 ↔ P 3300025427873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 366669491986 ≠ iter k 3300025427873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1214: u = 409824419 + 1214*452984832 = 550333410467, B = 316992044429074, arrivals 245/199. -/
theorem cell28_arrivals :
    iter 245 316992044429074 = 1 ∧ iter 199 2852928399861665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316992044429074 ↔ P 2852928399861665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 316992044429074 = iter 244 2852928399861665 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1214: [2, 3, 4, 9, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5598226 ≠ iter k 50384033 ∧
    iter k 11194642 ≠ iter k 100751777 ∧
    iter k 22387474 ≠ iter k 201487265 ∧
    iter k 716435218 ≠ iter k 6447916961 ∧
    iter k 22920064786 ≠ iter k 206280583073 ∧
    iter k 91669950226 ≠ iter k 825029552033 ∧
    iter k 366669491986 ≠ iter k 3300025427873 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1214
