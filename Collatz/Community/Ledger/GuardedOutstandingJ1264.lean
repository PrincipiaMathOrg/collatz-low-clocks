set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1264.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1264, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1264 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1264.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1264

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










/-- Cell 0 at j = 1264: u = 0 + 1264*2 = 2528, B = 1456210, arrivals 65/92. -/
theorem cell0_arrivals :
    iter 65 1456210 = 1 ∧ iter 92 13105889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1456210 ↔ P 13105889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1456210 ≠ iter k 13105889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1264: u = 1 + 1264*4 = 5057, B = 2912914, arrivals 66/139. -/
theorem cell1_arrivals :
    iter 66 2912914 = 1 ∧ iter 139 26216225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2912914 ↔ P 26216225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2912914 ≠ iter k 26216225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1264: u = 7 + 1264*8 = 10119, B = 5828626, arrivals 67/186. -/
theorem cell2_arrivals :
    iter 67 5828626 = 1 ∧ iter 186 52457633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5828626 ↔ P 52457633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5828626 ≠ iter k 52457633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1264: u = 11 + 1264*16 = 20235, B = 11655442, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 11655442 = 1 ∧ iter 103 104898977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11655442 ↔ P 104898977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 209. -/
theorem cell3_meet : iter 76 11655442 = iter 76 104898977 := by
  decide +kernel
/-- Cell 4 at j = 1264: u = 19 + 1264*32 = 40467, B = 23309074, arrivals 69/104. -/
theorem cell4_arrivals :
    iter 69 23309074 = 1 ∧ iter 104 209781665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23309074 ↔ P 209781665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23309074 ≠ iter k 209781665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1264: u = 3 + 1264*64 = 80899, B = 46597906, arrivals 70/70. -/
theorem cell5_arrivals :
    iter 70 46597906 = 1 ∧ iter 70 419381153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46597906 ↔ P 419381153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 553520. -/
theorem cell5_meet : iter 27 46597906 = iter 27 419381153 := by
  decide +kernel
/-- Cell 6 at j = 1264: u = 99 + 1264*128 = 161891, B = 93249298, arrivals 182/293. -/
theorem cell6_arrivals :
    iter 182 93249298 = 1 ∧ iter 293 839243681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93249298 ↔ P 839243681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 93249298 ≠ iter k 839243681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1264: u = 35 + 1264*256 = 323619, B = 186404626, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 186404626 = 1 ∧ iter 121 1677641633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186404626 ↔ P 1677641633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18661511. -/
theorem cell7_meet : iter 16 186404626 = iter 16 1677641633 := by
  decide +kernel
/-- Cell 8 at j = 1264: u = 419 + 1264*512 = 647587, B = 373010194, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 373010194 = 1 ∧ iter 73 3357091745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373010194 ↔ P 3357091745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 28007354. -/
theorem cell8_meet : iter 18 373010194 = iter 18 3357091745 := by
  decide +kernel
/-- Cell 9 at j = 1264: u = 675 + 1264*1024 = 1295011, B = 745926418, arrivals 109/166. -/
theorem cell9_arrivals :
    iter 109 745926418 = 1 ∧ iter 166 6713337761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745926418 ↔ P 6713337761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 745926418 ≠ iter k 6713337761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1264: u = 163 + 1264*2048 = 2588835, B = 1491169042, arrivals 102/205. -/
theorem cell10_arrivals :
    iter 102 1491169042 = 1 ∧ iter 205 13420521377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1491169042 ↔ P 13420521377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1491169042 ≠ iter k 13420521377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1264: u = 1187 + 1264*4096 = 5178531, B = 2982833938, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 2982833938 = 1 ∧ iter 103 26845505441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2982833938 ↔ P 26845505441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 337088. -/
theorem cell11_meet : iter 67 2982833938 = iter 67 26845505441 := by
  decide +kernel
/-- Cell 12 at j = 1264: u = 7331 + 1264*8192 = 10362019, B = 5968523026, arrivals 158/104. -/
theorem cell12_arrivals :
    iter 158 5968523026 = 1 ∧ iter 104 53716707233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5968523026 ↔ P 53716707233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 5968523026 = iter 157 53716707233 := by
  decide +kernel
/-- Cell 13 at j = 1264: u = 3235 + 1264*16384 = 20712611, B = 11930464018, arrivals 127/159. -/
theorem cell13_arrivals :
    iter 127 11930464018 = 1 ∧ iter 159 107374176161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11930464018 ↔ P 107374176161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 11930464018 = iter 158 107374176161 := by
  decide +kernel
/-- Cell 14 at j = 1264: u = 11427 + 1264*32768 = 41430179, B = 23863783186, arrivals 114/128. -/
theorem cell14_arrivals :
    iter 114 23863783186 = 1 ∧ iter 128 214774048673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23863783186 ↔ P 214774048673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 2. -/
theorem cell14_meet : iter 127 23863783186 = iter 127 214774048673 := by
  decide +kernel
/-- Cell 16 at j = 1264: u = 27811 + 1264*131072 = 165702819, B = 95444823826, arrivals 303/162. -/
theorem cell16_arrivals :
    iter 303 95444823826 = 1 ∧ iter 162 859003414433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95444823826 ↔ P 859003414433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 95444823826 ≠ iter k 859003414433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1264: u = 224419 + 1264*262144 = 331574435, B = 190986874642, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 190986874642 = 1 ∧ iter 131 1718881871777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190986874642 ↔ P 1718881871777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 452. -/
theorem cell17_meet : iter 119 190986874642 = iter 119 1718881871777 := by
  decide +kernel
/-- Cell 18 at j = 1264: u = 93347 + 1264*524288 = 662793379, B = 381768986386, arrivals 132/156. -/
theorem cell18_arrivals :
    iter 132 381768986386 = 1 ∧ iter 156 3435920877473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381768986386 ↔ P 3435920877473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 381768986386 = iter 155 3435920877473 := by
  decide +kernel
/-- Cell 28 at j = 1264: u = 409824419 + 1264*452984832 = 572982652067, B = 330038007590674, arrivals 226/237. -/
theorem cell28_arrivals :
    iter 226 330038007590674 = 1 ∧ iter 237 2970342068316065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330038007590674 ↔ P 2970342068316065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 330038007590674 ≠ iter k 2970342068316065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1264: [0, 1, 2, 4, 6, 9, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1456210 ≠ iter k 13105889 ∧
    iter k 2912914 ≠ iter k 26216225 ∧
    iter k 5828626 ≠ iter k 52457633 ∧
    iter k 23309074 ≠ iter k 209781665 ∧
    iter k 93249298 ≠ iter k 839243681 ∧
    iter k 745926418 ≠ iter k 6713337761 ∧
    iter k 1491169042 ≠ iter k 13420521377 ∧
    iter k 95444823826 ≠ iter k 859003414433 ∧
    iter k 330038007590674 ≠ iter k 2970342068316065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1264
