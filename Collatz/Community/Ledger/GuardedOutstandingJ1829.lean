set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1829.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1829, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1829 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1829.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1829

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










/-- Cell 0 at j = 1829: u = 0 + 1829*2 = 3658, B = 2107090, arrivals 86/175. -/
theorem cell0_arrivals :
    iter 86 2107090 = 1 ∧ iter 175 18963809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2107090 ↔ P 18963809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2107090 ≠ iter k 18963809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1829: u = 1 + 1829*4 = 7317, B = 4214674, arrivals 103/103. -/
theorem cell1_arrivals :
    iter 103 4214674 = 1 ∧ iter 103 37932065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4214674 ↔ P 37932065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 911. -/
theorem cell1_meet : iter 74 4214674 = iter 74 37932065 := by
  decide +kernel
/-- Cell 2 at j = 1829: u = 7 + 1829*8 = 14639, B = 8432146, arrivals 74/104. -/
theorem cell2_arrivals :
    iter 74 8432146 = 1 ∧ iter 104 75889313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8432146 ↔ P 75889313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 8432146 = iter 103 75889313 := by
  decide +kernel
/-- Cell 3 at j = 1829: u = 11 + 1829*16 = 29275, B = 16862482, arrivals 143/143. -/
theorem cell3_arrivals :
    iter 143 16862482 = 1 ∧ iter 143 151762337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16862482 ↔ P 151762337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 3530. -/
theorem cell3_meet : iter 120 16862482 = iter 120 151762337 := by
  decide +kernel
/-- Cell 4 at j = 1829: u = 19 + 1829*32 = 58547, B = 33723154, arrivals 152/90. -/
theorem cell4_arrivals :
    iter 152 33723154 = 1 ∧ iter 90 303508385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33723154 ↔ P 303508385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 33723154 = iter 151 303508385 := by
  decide +kernel
/-- Cell 5 at j = 1829: u = 3 + 1829*64 = 117059, B = 67426066, arrivals 180/180. -/
theorem cell5_arrivals :
    iter 180 67426066 = 1 ∧ iter 180 606834593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67426066 ↔ P 606834593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 97312934. -/
theorem cell5_meet : iter 28 67426066 = iter 28 606834593 := by
  decide +kernel
/-- Cell 6 at j = 1829: u = 99 + 1829*128 = 234211, B = 134905618, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 134905618 = 1 ∧ iter 146 1214150561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134905618 ↔ P 1214150561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 497. -/
theorem cell6_meet : iter 129 134905618 = iter 129 1214150561 := by
  decide +kernel
/-- Cell 7 at j = 1829: u = 35 + 1829*256 = 468259, B = 269717266, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 269717266 = 1 ∧ iter 182 2427455393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269717266 ↔ P 2427455393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 47. -/
theorem cell7_meet : iter 116 269717266 = iter 116 2427455393 := by
  decide +kernel
/-- Cell 8 at j = 1829: u = 419 + 1829*512 = 936867, B = 539635474, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 539635474 = 1 ∧ iter 110 4856719265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539635474 ↔ P 4856719265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 17093684. -/
theorem cell8_meet : iter 24 539635474 = iter 24 4856719265 := by
  decide +kernel
/-- Cell 9 at j = 1829: u = 675 + 1829*1024 = 1873571, B = 1079176978, arrivals 81/81. -/
theorem cell9_arrivals :
    iter 81 1079176978 = 1 ∧ iter 81 9712592801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079176978 ↔ P 9712592801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 1802693. -/
theorem cell9_meet : iter 33 1079176978 = iter 33 9712592801 := by
  decide +kernel
/-- Cell 10 at j = 1829: u = 163 + 1829*2048 = 3745955, B = 2157670162, arrivals 196/196. -/
theorem cell10_arrivals :
    iter 196 2157670162 = 1 ∧ iter 196 19419031457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2157670162 ↔ P 19419031457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 103, value 37118. -/
theorem cell10_meet : iter 103 2157670162 = iter 103 19419031457 := by
  decide +kernel
/-- Cell 11 at j = 1829: u = 1187 + 1829*4096 = 7492771, B = 4315836178, arrivals 186/213. -/
theorem cell11_arrivals :
    iter 186 4315836178 = 1 ∧ iter 213 38842525601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4315836178 ↔ P 38842525601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4315836178 ≠ iter k 38842525601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1829: u = 7331 + 1829*8192 = 14990499, B = 8634527506, arrivals 84/160. -/
theorem cell12_arrivals :
    iter 84 8634527506 = 1 ∧ iter 160 77710747553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8634527506 ↔ P 77710747553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 8634527506 = iter 159 77710747553 := by
  decide +kernel
/-- Cell 13 at j = 1829: u = 3235 + 1829*16384 = 29969571, B = 17262472978, arrivals 188/188. -/
theorem cell13_arrivals :
    iter 188 17262472978 = 1 ∧ iter 188 155362256801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17262472978 ↔ P 155362256801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 3863. -/
theorem cell13_meet : iter 95 17262472978 = iter 95 155362256801 := by
  decide +kernel
/-- Cell 14 at j = 1829: u = 11427 + 1829*32768 = 59944099, B = 34527801106, arrivals 200/189. -/
theorem cell14_arrivals :
    iter 200 34527801106 = 1 ∧ iter 189 310750209953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34527801106 ↔ P 310750209953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34527801106 ≠ iter k 310750209953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1829: u = 27811 + 1829*131072 = 239758499, B = 138100895506, arrivals 191/172. -/
theorem cell16_arrivals :
    iter 191 138100895506 = 1 ∧ iter 172 1242908059553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138100895506 ↔ P 1242908059553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 138100895506 ≠ iter k 1242908059553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1829: u = 224419 + 1829*262144 = 479685795, B = 276299018002, arrivals 119/230. -/
theorem cell17_arrivals :
    iter 119 276299018002 = 1 ∧ iter 230 2486691162017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276299018002 ↔ P 2486691162017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 276299018002 ≠ iter k 2486691162017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1829: u = 93347 + 1829*524288 = 959016099, B = 552393273106, arrivals 120/204. -/
theorem cell18_arrivals :
    iter 120 552393273106 = 1 ∧ iter 204 4971539457953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552393273106 ↔ P 4971539457953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 552393273106 = iter 203 4971539457953 := by
  decide +kernel
/-- Cell 28 at j = 1829: u = 409824419 + 1829*452984832 = 828919082147, B = 477457391316754, arrivals 293/163. -/
theorem cell28_arrivals :
    iter 293 477457391316754 = 1 ∧ iter 163 4297116521850785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477457391316754 ↔ P 4297116521850785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 477457391316754 = iter 292 4297116521850785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1829: [0, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2107090 ≠ iter k 18963809 ∧
    iter k 4315836178 ≠ iter k 38842525601 ∧
    iter k 34527801106 ≠ iter k 310750209953 ∧
    iter k 138100895506 ≠ iter k 1242908059553 ∧
    iter k 276299018002 ≠ iter k 2486691162017 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1829
