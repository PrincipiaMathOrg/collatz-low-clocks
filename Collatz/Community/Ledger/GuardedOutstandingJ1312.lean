set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1312.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1312, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1312 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1312.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1312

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










/-- Cell 0 at j = 1312: u = 0 + 1312*2 = 2624, B = 1511506, arrivals 65/127. -/
theorem cell0_arrivals :
    iter 65 1511506 = 1 ∧ iter 127 13603553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1511506 ↔ P 13603553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1511506 = iter 126 13603553 := by
  decide +kernel
/-- Cell 1 at j = 1312: u = 1 + 1312*4 = 5249, B = 3023506, arrivals 63/204. -/
theorem cell1_arrivals :
    iter 63 3023506 = 1 ∧ iter 204 27211553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3023506 ↔ P 27211553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3023506 ≠ iter k 27211553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1312: u = 7 + 1312*8 = 10503, B = 6049810, arrivals 121/148. -/
theorem cell2_arrivals :
    iter 121 6049810 = 1 ∧ iter 148 54448289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6049810 ↔ P 54448289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6049810 ≠ iter k 54448289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1312: u = 11 + 1312*16 = 21003, B = 12097810, arrivals 206/206. -/
theorem cell3_arrivals :
    iter 206 12097810 = 1 ∧ iter 206 108880289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12097810 ↔ P 108880289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 12818. -/
theorem cell3_meet : iter 124 12097810 = iter 124 108880289 := by
  decide +kernel
/-- Cell 4 at j = 1312: u = 19 + 1312*32 = 42003, B = 24193810, arrivals 93/215. -/
theorem cell4_arrivals :
    iter 93 24193810 = 1 ∧ iter 215 217744289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24193810 ↔ P 217744289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 214, value 2. -/
theorem cell4_meet : iter 214 24193810 = iter 214 217744289 := by
  decide +kernel
/-- Cell 5 at j = 1312: u = 3 + 1312*64 = 83971, B = 48367378, arrivals 132/94. -/
theorem cell5_arrivals :
    iter 132 48367378 = 1 ∧ iter 94 435306401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48367378 ↔ P 435306401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 48367378 = iter 131 435306401 := by
  decide +kernel
/-- Cell 6 at j = 1312: u = 99 + 1312*128 = 168035, B = 96788242, arrivals 87/125. -/
theorem cell6_arrivals :
    iter 87 96788242 = 1 ∧ iter 125 871094177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96788242 ↔ P 871094177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 96788242 = iter 124 871094177 := by
  decide +kernel
/-- Cell 7 at j = 1312: u = 35 + 1312*256 = 335907, B = 193482514, arrivals 69/69. -/
theorem cell7_arrivals :
    iter 69 193482514 = 1 ∧ iter 69 1741342625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193482514 ↔ P 1741342625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19370099. -/
theorem cell7_meet : iter 16 193482514 = iter 16 1741342625 := by
  decide +kernel
/-- Cell 8 at j = 1312: u = 419 + 1312*512 = 672163, B = 387165970, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 387165970 = 1 ∧ iter 127 3484493729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387165970 ↔ P 3484493729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 29070236. -/
theorem cell8_meet : iter 18 387165970 = iter 18 3484493729 := by
  decide +kernel
/-- Cell 9 at j = 1312: u = 675 + 1312*1024 = 1344163, B = 774237970, arrivals 136/98. -/
theorem cell9_arrivals :
    iter 136 774237970 = 1 ∧ iter 98 6968141729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774237970 ↔ P 6968141729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 774237970 = iter 135 6968141729 := by
  decide +kernel
/-- Cell 10 at j = 1312: u = 163 + 1312*2048 = 2687139, B = 1547792146, arrivals 72/235. -/
theorem cell10_arrivals :
    iter 72 1547792146 = 1 ∧ iter 235 13930129313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1547792146 ↔ P 13930129313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1547792146 ≠ iter k 13930129313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1312: u = 1187 + 1312*4096 = 5375139, B = 3096080146, arrivals 260/241. -/
theorem cell11_arrivals :
    iter 260 3096080146 = 1 ∧ iter 241 27864721313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3096080146 ↔ P 27864721313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3096080146 ≠ iter k 27864721313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1312: u = 7331 + 1312*8192 = 10755235, B = 6195015442, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 6195015442 = 1 ∧ iter 188 55755138977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6195015442 ↔ P 55755138977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6195015442 ≠ iter k 55755138977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1312: u = 3235 + 1312*16384 = 21499043, B = 12383448850, arrivals 243/289. -/
theorem cell13_arrivals :
    iter 243 12383448850 = 1 ∧ iter 289 111451039649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12383448850 ↔ P 111451039649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 288, value 2. -/
theorem cell13_meet : iter 288 12383448850 = iter 288 111451039649 := by
  decide +kernel
/-- Cell 14 at j = 1312: u = 11427 + 1312*32768 = 43003043, B = 24769752850, arrivals 217/171. -/
theorem cell14_arrivals :
    iter 217 24769752850 = 1 ∧ iter 171 222927775649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24769752850 ↔ P 222927775649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 24769752850 = iter 216 222927775649 := by
  decide +kernel
/-- Cell 16 at j = 1312: u = 27811 + 1312*131072 = 171994275, B = 99068702482, arrivals 143/200. -/
theorem cell16_arrivals :
    iter 143 99068702482 = 1 ∧ iter 200 891618322337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99068702482 ↔ P 891618322337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 99068702482 ≠ iter k 891618322337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1312: u = 224419 + 1312*262144 = 344157347, B = 198234631954, arrivals 239/220. -/
theorem cell17_arrivals :
    iter 239 198234631954 = 1 ∧ iter 220 1784111687585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198234631954 ↔ P 1784111687585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 198234631954 ≠ iter k 1784111687585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1312: u = 93347 + 1312*524288 = 687959203, B = 396264501010, arrivals 248/248. -/
theorem cell18_arrivals :
    iter 248 396264501010 = 1 ∧ iter 248 3566380509089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396264501010 ↔ P 3566380509089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 3422. -/
theorem cell18_meet : iter 152 396264501010 = iter 152 3566380509089 := by
  decide +kernel
/-- Cell 28 at j = 1312: u = 409824419 + 1312*452984832 = 594725924003, B = 342562132225810, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 342562132225810 = 1 ∧ iter 234 3083059190032289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342562132225810 ↔ P 3083059190032289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 170123717. -/
theorem cell28_meet : iter 78 342562132225810 = iter 78 3083059190032289 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1312: [1, 2, 10, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3023506 ≠ iter k 27211553 ∧
    iter k 6049810 ≠ iter k 54448289 ∧
    iter k 1547792146 ≠ iter k 13930129313 ∧
    iter k 3096080146 ≠ iter k 27864721313 ∧
    iter k 6195015442 ≠ iter k 55755138977 ∧
    iter k 99068702482 ≠ iter k 891618322337 ∧
    iter k 198234631954 ≠ iter k 1784111687585 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1312
