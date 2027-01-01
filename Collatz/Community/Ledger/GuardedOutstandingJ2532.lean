set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2532.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2532, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2532 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2532.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2532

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










/-- Cell 0 at j = 2532: u = 0 + 2532*2 = 5064, B = 2916946, arrivals 131/147. -/
theorem cell0_arrivals :
    iter 131 2916946 = 1 ∧ iter 147 26252513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2916946 ↔ P 26252513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 2916946 = iter 146 26252513 := by
  decide +kernel
/-- Cell 1 at j = 2532: u = 1 + 2532*4 = 10129, B = 5834386, arrivals 121/140. -/
theorem cell1_arrivals :
    iter 121 5834386 = 1 ∧ iter 140 52509473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5834386 ↔ P 52509473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5834386 ≠ iter k 52509473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2532: u = 7 + 2532*8 = 20263, B = 11671570, arrivals 206/206. -/
theorem cell2_arrivals :
    iter 206 11671570 = 1 ∧ iter 206 105044129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11671570 ↔ P 105044129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 948611. -/
theorem cell2_meet : iter 48 11671570 = iter 48 105044129 := by
  decide +kernel
/-- Cell 3 at j = 2532: u = 11 + 2532*16 = 40523, B = 23341330, arrivals 237/161. -/
theorem cell3_arrivals :
    iter 237 23341330 = 1 ∧ iter 161 210071969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23341330 ↔ P 210071969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 236, value 2. -/
theorem cell3_meet : iter 236 23341330 = iter 236 210071969 := by
  decide +kernel
/-- Cell 4 at j = 2532: u = 19 + 2532*32 = 81043, B = 46680850, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 46680850 = 1 ∧ iter 105 420127649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46680850 ↔ P 420127649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 1752509. -/
theorem cell4_meet : iter 19 46680850 = iter 19 420127649 := by
  decide +kernel
/-- Cell 5 at j = 2532: u = 3 + 2532*64 = 162051, B = 93341458, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 93341458 = 1 ∧ iter 136 840073121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93341458 ↔ P 840073121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 4736090. -/
theorem cell5_meet : iter 36 93341458 = iter 36 840073121 := by
  decide +kernel
/-- Cell 6 at j = 2532: u = 99 + 2532*128 = 324195, B = 186736402, arrivals 137/183. -/
theorem cell6_arrivals :
    iter 137 186736402 = 1 ∧ iter 183 1680627617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186736402 ↔ P 1680627617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 186736402 = iter 182 1680627617 := by
  decide +kernel
/-- Cell 7 at j = 2532: u = 35 + 2532*256 = 648227, B = 373378834, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 373378834 = 1 ∧ iter 73 3360409505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373378834 ↔ P 3360409505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37380044. -/
theorem cell7_meet : iter 16 373378834 = iter 16 3360409505 := by
  decide +kernel
/-- Cell 8 at j = 2532: u = 419 + 2532*512 = 1296803, B = 746958610, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 746958610 = 1 ∧ iter 185 6722627489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746958610 ↔ P 6722627489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 9475058. -/
theorem cell8_meet : iter 38 746958610 = iter 38 6722627489 := by
  decide +kernel
/-- Cell 9 at j = 2532: u = 675 + 2532*1024 = 2593443, B = 1493823250, arrivals 110/194. -/
theorem cell9_arrivals :
    iter 110 1493823250 = 1 ∧ iter 194 13444409249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1493823250 ↔ P 13444409249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1493823250 = iter 193 13444409249 := by
  decide +kernel
/-- Cell 10 at j = 2532: u = 163 + 2532*2048 = 5185699, B = 2986962706, arrivals 149/160. -/
theorem cell10_arrivals :
    iter 149 2986962706 = 1 ∧ iter 160 26882664353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2986962706 ↔ P 26882664353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2986962706 ≠ iter k 26882664353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2532: u = 1187 + 2532*4096 = 10372259, B = 5974421266, arrivals 150/123. -/
theorem cell11_arrivals :
    iter 150 5974421266 = 1 ∧ iter 123 53769791393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5974421266 ↔ P 53769791393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5974421266 ≠ iter k 53769791393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2532: u = 7331 + 2532*8192 = 20749475, B = 11951697682, arrivals 216/227. -/
theorem cell12_arrivals :
    iter 216 11951697682 = 1 ∧ iter 227 107565279137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11951697682 ↔ P 107565279137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11951697682 ≠ iter k 107565279137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2532: u = 3235 + 2532*16384 = 41487523, B = 23896813330, arrivals 228/163. -/
theorem cell13_arrivals :
    iter 228 23896813330 = 1 ∧ iter 163 215071319969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23896813330 ↔ P 215071319969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23896813330 ≠ iter k 215071319969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2532: u = 11427 + 2532*32768 = 82980003, B = 47796481810, arrivals 164/153. -/
theorem cell14_arrivals :
    iter 164 47796481810 = 1 ∧ iter 153 430168336289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47796481810 ↔ P 430168336289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47796481810 ≠ iter k 430168336289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2532: u = 27811 + 2532*131072 = 331902115, B = 191175618322, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 191175618322 = 1 ∧ iter 163 1720580564897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191175618322 ↔ P 1720580564897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 25605407. -/
theorem cell16_meet : iter 62 191175618322 = iter 62 1720580564897 := by
  decide +kernel
/-- Cell 17 at j = 2532: u = 224419 + 2532*262144 = 663973027, B = 382448463634, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 382448463634 = 1 ∧ iter 175 3442036172705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382448463634 ↔ P 3442036172705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 6402980. -/
theorem cell17_meet : iter 65 382448463634 = iter 65 3442036172705 := by
  decide +kernel
/-- Cell 18 at j = 2532: u = 93347 + 2532*524288 = 1327590563, B = 764692164370, arrivals 176/176. -/
theorem cell18_arrivals :
    iter 176 764692164370 = 1 ∧ iter 176 6882229479329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764692164370 ↔ P 6882229479329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 50520854. -/
theorem cell18_meet : iter 44 764692164370 = iter 44 6882229479329 := by
  decide +kernel
/-- Cell 28 at j = 2532: u = 409824419 + 2532*452984832 = 1147367419043, B = 660883633368850, arrivals 330/238. -/
theorem cell28_arrivals :
    iter 330 660883633368850 = 1 ∧ iter 238 5947952700319649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660883633368850 ↔ P 5947952700319649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 329, value 2. -/
theorem cell28_meet : iter 329 660883633368850 = iter 329 5947952700319649 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2532: [1, 10, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5834386 ≠ iter k 52509473 ∧
    iter k 2986962706 ≠ iter k 26882664353 ∧
    iter k 5974421266 ≠ iter k 53769791393 ∧
    iter k 11951697682 ≠ iter k 107565279137 ∧
    iter k 23896813330 ≠ iter k 215071319969 ∧
    iter k 47796481810 ≠ iter k 430168336289 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2532
