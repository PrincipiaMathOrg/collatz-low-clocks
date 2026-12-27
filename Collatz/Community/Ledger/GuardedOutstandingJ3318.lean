set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3318.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3318, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3318 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3318.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3318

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










/-- Cell 0 at j = 3318: u = 0 + 3318*2 = 6636, B = 3822418, arrivals 133/171. -/
theorem cell0_arrivals :
    iter 133 3822418 = 1 ∧ iter 171 34401761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3822418 ↔ P 34401761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3822418 = iter 170 34401761 := by
  decide +kernel
/-- Cell 1 at j = 3318: u = 1 + 3318*4 = 13273, B = 7645330, arrivals 61/123. -/
theorem cell1_arrivals :
    iter 61 7645330 = 1 ∧ iter 123 68807969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7645330 ↔ P 68807969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7645330 = iter 122 68807969 := by
  decide +kernel
/-- Cell 2 at j = 3318: u = 7 + 3318*8 = 26551, B = 15293458, arrivals 116/97. -/
theorem cell2_arrivals :
    iter 116 15293458 = 1 ∧ iter 97 137641121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15293458 ↔ P 137641121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15293458 ≠ iter k 137641121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3318: u = 11 + 3318*16 = 53099, B = 30585106, arrivals 98/209. -/
theorem cell3_arrivals :
    iter 98 30585106 = 1 ∧ iter 209 275265953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30585106 ↔ P 275265953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30585106 ≠ iter k 275265953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3318: u = 19 + 3318*32 = 106195, B = 61168402, arrivals 137/240. -/
theorem cell4_arrivals :
    iter 137 61168402 = 1 ∧ iter 240 550515617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61168402 ↔ P 550515617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61168402 ≠ iter k 550515617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3318: u = 3 + 3318*64 = 212355, B = 122316562, arrivals 176/165. -/
theorem cell5_arrivals :
    iter 176 122316562 = 1 ∧ iter 165 1100849057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122316562 ↔ P 1100849057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122316562 ≠ iter k 1100849057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3318: u = 99 + 3318*128 = 424803, B = 244686610, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 244686610 = 1 ∧ iter 139 2202179489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244686610 ↔ P 2202179489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 872948. -/
theorem cell6_meet : iter 43 244686610 = iter 43 2202179489 := by
  decide +kernel
/-- Cell 7 at j = 3318: u = 35 + 3318*256 = 849443, B = 489279250, arrivals 167/140. -/
theorem cell7_arrivals :
    iter 167 489279250 = 1 ∧ iter 140 4403513249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489279250 ↔ P 4403513249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 489279250 ≠ iter k 4403513249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3318: u = 419 + 3318*512 = 1699235, B = 978759442, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 978759442 = 1 ∧ iter 141 8808834977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978759442 ↔ P 8808834977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 34878971. -/
theorem cell8_meet : iter 27 978759442 = iter 27 8808834977 := by
  decide +kernel
/-- Cell 9 at j = 3318: u = 675 + 3318*1024 = 3398307, B = 1957424914, arrivals 131/188. -/
theorem cell9_arrivals :
    iter 131 1957424914 = 1 ∧ iter 188 17616824225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1957424914 ↔ P 17616824225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1957424914 ≠ iter k 17616824225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3318: u = 163 + 3318*2048 = 6795427, B = 3914166034, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 3914166034 = 1 ∧ iter 170 35227494305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3914166034 ↔ P 35227494305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 5690. -/
theorem cell10_meet : iter 124 3914166034 = iter 124 35227494305 := by
  decide +kernel
/-- Cell 11 at j = 3318: u = 1187 + 3318*4096 = 13591715, B = 7828827922, arrivals 236/152. -/
theorem cell11_arrivals :
    iter 236 7828827922 = 1 ∧ iter 152 70459451297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7828827922 ↔ P 70459451297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 7828827922 = iter 235 70459451297 := by
  decide +kernel
/-- Cell 12 at j = 3318: u = 7331 + 3318*8192 = 27188387, B = 15660510994, arrivals 107/180. -/
theorem cell12_arrivals :
    iter 107 15660510994 = 1 ∧ iter 180 140944598945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15660510994 ↔ P 140944598945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15660510994 ≠ iter k 140944598945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3318: u = 3235 + 3318*16384 = 54365347, B = 31314439954, arrivals 119/230. -/
theorem cell13_arrivals :
    iter 119 31314439954 = 1 ∧ iter 230 281829959585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31314439954 ↔ P 281829959585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31314439954 ≠ iter k 281829959585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3318: u = 11427 + 3318*32768 = 108735651, B = 62631735058, arrivals 109/250. -/
theorem cell14_arrivals :
    iter 109 62631735058 = 1 ∧ iter 250 563685615521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62631735058 ↔ P 563685615521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62631735058 ≠ iter k 563685615521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3318: u = 27811 + 3318*131072 = 434924707, B = 250516631314, arrivals 157/184. -/
theorem cell16_arrivals :
    iter 157 250516631314 = 1 ∧ iter 184 2254649681825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250516631314 ↔ P 2254649681825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 250516631314 ≠ iter k 2254649681825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3318: u = 224419 + 3318*262144 = 870018211, B = 501130489618, arrivals 177/223. -/
theorem cell17_arrivals :
    iter 177 501130489618 = 1 ∧ iter 223 4510174406561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501130489618 ↔ P 4510174406561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 501130489618 = iter 222 4510174406561 := by
  decide +kernel
/-- Cell 18 at j = 3318: u = 93347 + 3318*524288 = 1739680931, B = 1002056216338, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 1002056216338 = 1 ∧ iter 178 9018505947041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002056216338 ↔ P 9018505947041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 47130680. -/
theorem cell18_meet : iter 54 1002056216338 = iter 54 9018505947041 := by
  decide +kernel
/-- Cell 28 at j = 3318: u = 409824419 + 3318*452984832 = 1503413496995, B = 865966174269202, arrivals 243/305. -/
theorem cell28_arrivals :
    iter 243 865966174269202 = 1 ∧ iter 305 7793695568422817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865966174269202 ↔ P 7793695568422817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 865966174269202 = iter 304 7793695568422817 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3318: [2, 3, 4, 5, 7, 9, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15293458 ≠ iter k 137641121 ∧
    iter k 30585106 ≠ iter k 275265953 ∧
    iter k 61168402 ≠ iter k 550515617 ∧
    iter k 122316562 ≠ iter k 1100849057 ∧
    iter k 489279250 ≠ iter k 4403513249 ∧
    iter k 1957424914 ≠ iter k 17616824225 ∧
    iter k 15660510994 ≠ iter k 140944598945 ∧
    iter k 31314439954 ≠ iter k 281829959585 ∧
    iter k 62631735058 ≠ iter k 563685615521 ∧
    iter k 250516631314 ≠ iter k 2254649681825 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3318
