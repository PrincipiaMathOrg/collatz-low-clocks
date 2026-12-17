set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 64.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 64, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 64 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 64.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ64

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










/-- Cell 0 at j = 64: u = 0 + 64*2 = 128, B = 73810, arrivals 64/94. -/
theorem cell0_arrivals :
    iter 64 73810 = 1 ∧ iter 94 664289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73810 ↔ P 664289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 93, value 2. -/
theorem cell0_meet : iter 93 73810 = iter 93 664289 := by
  decide +kernel
/-- Cell 1 at j = 64: u = 1 + 64*4 = 257, B = 148114, arrivals 103/168. -/
theorem cell1_arrivals :
    iter 103 148114 = 1 ∧ iter 168 1333025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148114 ↔ P 1333025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 148114 ≠ iter k 1333025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 64: u = 7 + 64*8 = 519, B = 299026, arrivals 66/85. -/
theorem cell2_arrivals :
    iter 66 299026 = 1 ∧ iter 85 2691233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299026 ↔ P 2691233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 299026 ≠ iter k 2691233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 64: u = 11 + 64*16 = 1035, B = 596242, arrivals 97/170. -/
theorem cell3_arrivals :
    iter 97 596242 = 1 ∧ iter 170 5366177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596242 ↔ P 5366177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 596242 ≠ iter k 5366177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 64: u = 19 + 64*32 = 2067, B = 1190674, arrivals 98/171. -/
theorem cell4_arrivals :
    iter 98 1190674 = 1 ∧ iter 171 10716065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190674 ↔ P 10716065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1190674 ≠ iter k 10716065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 64: u = 3 + 64*64 = 4099, B = 2361106, arrivals 69/69. -/
theorem cell5_arrivals :
    iter 69 2361106 = 1 ∧ iter 69 21249953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2361106 ↔ P 21249953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 265925. -/
theorem cell5_meet : iter 19 2361106 = iter 19 21249953 := by
  decide +kernel
/-- Cell 6 at j = 64: u = 99 + 64*128 = 8291, B = 4775698, arrivals 70/173. -/
theorem cell6_arrivals :
    iter 70 4775698 = 1 ∧ iter 173 42981281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4775698 ↔ P 42981281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 4775698 ≠ iter k 42981281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 64: u = 35 + 64*256 = 16419, B = 9457426, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 9457426 = 1 ∧ iter 109 85116833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9457426 ↔ P 85116833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 946811. -/
theorem cell7_meet : iter 16 9457426 = iter 16 85116833 := by
  decide +kernel
/-- Cell 8 at j = 64: u = 419 + 64*512 = 33187, B = 19115794, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 19115794 = 1 ∧ iter 91 172042145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19115794 ↔ P 172042145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1435304. -/
theorem cell8_meet : iter 18 19115794 = iter 18 172042145 := by
  decide +kernel
/-- Cell 9 at j = 64: u = 675 + 64*1024 = 66211, B = 38137618, arrivals 73/122. -/
theorem cell9_arrivals :
    iter 73 38137618 = 1 ∧ iter 122 343238561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38137618 ↔ P 343238561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 38137618 ≠ iter k 343238561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 64: u = 163 + 64*2048 = 131235, B = 75591442, arrivals 150/242. -/
theorem cell10_arrivals :
    iter 150 75591442 = 1 ∧ iter 242 680322977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75591442 ↔ P 680322977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 241, value 2. -/
theorem cell10_meet : iter 241 75591442 = iter 241 680322977 := by
  decide +kernel
/-- Cell 11 at j = 64: u = 1187 + 64*4096 = 263331, B = 151678738, arrivals 132/89. -/
theorem cell11_arrivals :
    iter 132 151678738 = 1 ∧ iter 89 1365108641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151678738 ↔ P 1365108641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 151678738 ≠ iter k 1365108641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 64: u = 7331 + 64*8192 = 531619, B = 306212626, arrivals 76/141. -/
theorem cell12_arrivals :
    iter 76 306212626 = 1 ∧ iter 141 2755913633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306212626 ↔ P 2755913633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 306212626 ≠ iter k 2755913633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 64: u = 3235 + 64*16384 = 1051811, B = 605843218, arrivals 115/172. -/
theorem cell13_arrivals :
    iter 115 605843218 = 1 ∧ iter 172 5452588961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605843218 ↔ P 5452588961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 605843218 ≠ iter k 5452588961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 64: u = 11427 + 64*32768 = 2108579, B = 1214541586, arrivals 124/181. -/
theorem cell14_arrivals :
    iter 124 1214541586 = 1 ∧ iter 181 10930874273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214541586 ↔ P 10930874273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1214541586 ≠ iter k 10930874273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 64: u = 27811 + 64*131072 = 8416419, B = 4847857426, arrivals 178/167. -/
theorem cell16_arrivals :
    iter 178 4847857426 = 1 ∧ iter 167 43630716833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4847857426 ↔ P 43630716833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 4847857426 ≠ iter k 43630716833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 64: u = 224419 + 64*262144 = 17001635, B = 9792941842, arrivals 81/138. -/
theorem cell17_arrivals :
    iter 81 9792941842 = 1 ∧ iter 138 88136476577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9792941842 ↔ P 88136476577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 9792941842 ≠ iter k 88136476577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 64: u = 93347 + 64*524288 = 33647779, B = 19381120786, arrivals 96/185. -/
theorem cell18_arrivals :
    iter 96 19381120786 = 1 ∧ iter 185 174430087073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19381120786 ↔ P 174430087073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 19381120786 ≠ iter k 174430087073 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 64: u = 409824419 + 64*452984832 = 29400853667, B = 16934891712274, arrivals 152/198. -/
theorem cell28_arrivals :
    iter 152 16934891712274 = 1 ∧ iter 198 152414025410465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16934891712274 ↔ P 152414025410465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 16934891712274 = iter 197 152414025410465 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 64: [1, 2, 3, 4, 6, 9, 11, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 148114 ≠ iter k 1333025 ∧
    iter k 299026 ≠ iter k 2691233 ∧
    iter k 596242 ≠ iter k 5366177 ∧
    iter k 1190674 ≠ iter k 10716065 ∧
    iter k 4775698 ≠ iter k 42981281 ∧
    iter k 38137618 ≠ iter k 343238561 ∧
    iter k 151678738 ≠ iter k 1365108641 ∧
    iter k 306212626 ≠ iter k 2755913633 ∧
    iter k 605843218 ≠ iter k 5452588961 ∧
    iter k 1214541586 ≠ iter k 10930874273 ∧
    iter k 4847857426 ≠ iter k 43630716833 ∧
    iter k 9792941842 ≠ iter k 88136476577 ∧
    iter k 19381120786 ≠ iter k 174430087073 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ64
