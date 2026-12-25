set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1890.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1890, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1890 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1890.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1890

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










/-- Cell 0 at j = 1890: u = 0 + 1890*2 = 3780, B = 2177362, arrivals 156/175. -/
theorem cell0_arrivals :
    iter 156 2177362 = 1 ∧ iter 175 19596257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2177362 ↔ P 19596257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2177362 ≠ iter k 19596257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1890: u = 1 + 1890*4 = 7561, B = 4355218, arrivals 84/84. -/
theorem cell1_arrivals :
    iter 84 4355218 = 1 ∧ iter 84 39196961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4355218 ↔ P 39196961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 9335. -/
theorem cell1_meet : iter 58 4355218 = iter 58 39196961 := by
  decide +kernel
/-- Cell 2 at j = 1890: u = 7 + 1890*8 = 15127, B = 8713234, arrivals 66/204. -/
theorem cell2_arrivals :
    iter 66 8713234 = 1 ∧ iter 204 78419105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8713234 ↔ P 78419105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 8713234 = iter 203 78419105 := by
  decide +kernel
/-- Cell 3 at j = 1890: u = 11 + 1890*16 = 30251, B = 17424658, arrivals 121/159. -/
theorem cell3_arrivals :
    iter 121 17424658 = 1 ∧ iter 159 156821921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17424658 ↔ P 156821921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17424658 = iter 158 156821921 := by
  decide +kernel
/-- Cell 4 at j = 1890: u = 19 + 1890*32 = 60499, B = 34847506, arrivals 84/84. -/
theorem cell4_arrivals :
    iter 84 34847506 = 1 ∧ iter 84 313627553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34847506 ↔ P 313627553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 692. -/
theorem cell4_meet : iter 60 34847506 = iter 60 313627553 := by
  decide +kernel
/-- Cell 5 at j = 1890: u = 3 + 1890*64 = 120963, B = 69674770, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 69674770 = 1 ∧ iter 123 627072929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69674770 ↔ P 627072929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 14897540. -/
theorem cell5_meet : iter 26 69674770 = iter 26 627072929 := by
  decide +kernel
/-- Cell 6 at j = 1890: u = 99 + 1890*128 = 242019, B = 139403026, arrivals 143/181. -/
theorem cell6_arrivals :
    iter 143 139403026 = 1 ∧ iter 181 1254627233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139403026 ↔ P 1254627233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 139403026 = iter 180 1254627233 := by
  decide +kernel
/-- Cell 7 at j = 1890: u = 35 + 1890*256 = 483875, B = 278712082, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 278712082 = 1 ∧ iter 125 2508408737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278712082 ↔ P 2508408737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 1988675. -/
theorem cell7_meet : iter 42 278712082 = iter 42 2508408737 := by
  decide +kernel
/-- Cell 8 at j = 1890: u = 419 + 1890*512 = 968099, B = 557625106, arrivals 164/91. -/
theorem cell8_arrivals :
    iter 164 557625106 = 1 ∧ iter 91 5018625953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557625106 ↔ P 5018625953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 557625106 ≠ iter k 5018625953 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1890: u = 675 + 1890*1024 = 1936035, B = 1115156242, arrivals 81/230. -/
theorem cell9_arrivals :
    iter 81 1115156242 = 1 ∧ iter 230 10036406177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115156242 ↔ P 10036406177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1115156242 ≠ iter k 10036406177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1890: u = 163 + 1890*2048 = 3870883, B = 2229628690, arrivals 128/128. -/
theorem cell10_arrivals :
    iter 128 2229628690 = 1 ∧ iter 128 20066658209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2229628690 ↔ P 20066658209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 20999. -/
theorem cell10_meet : iter 69 2229628690 = iter 69 20066658209 := by
  decide +kernel
/-- Cell 11 at j = 1890: u = 1187 + 1890*4096 = 7742627, B = 4459753234, arrivals 159/156. -/
theorem cell11_arrivals :
    iter 159 4459753234 = 1 ∧ iter 156 40137779105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4459753234 ↔ P 40137779105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4459753234 ≠ iter k 40137779105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1890: u = 7331 + 1890*8192 = 15490211, B = 8922361618, arrivals 95/214. -/
theorem cell12_arrivals :
    iter 95 8922361618 = 1 ∧ iter 214 80301254561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8922361618 ↔ P 80301254561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8922361618 ≠ iter k 80301254561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1890: u = 3235 + 1890*16384 = 30968995, B = 17838141202, arrivals 131/207. -/
theorem cell13_arrivals :
    iter 131 17838141202 = 1 ∧ iter 207 160543270817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17838141202 ↔ P 160543270817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 17838141202 = iter 206 160543270817 := by
  decide +kernel
/-- Cell 14 at j = 1890: u = 11427 + 1890*32768 = 61942947, B = 35679137554, arrivals 97/235. -/
theorem cell14_arrivals :
    iter 97 35679137554 = 1 ∧ iter 235 321112237985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35679137554 ↔ P 321112237985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 234, value 2. -/
theorem cell14_meet : iter 234 35679137554 = iter 234 321112237985 := by
  decide +kernel
/-- Cell 16 at j = 1890: u = 27811 + 1890*131072 = 247753891, B = 142706241298, arrivals 210/164. -/
theorem cell16_arrivals :
    iter 210 142706241298 = 1 ∧ iter 164 1284356171681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142706241298 ↔ P 1284356171681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 142706241298 = iter 209 1284356171681 := by
  decide +kernel
/-- Cell 17 at j = 1890: u = 224419 + 1890*262144 = 495676579, B = 285509709586, arrivals 154/219. -/
theorem cell17_arrivals :
    iter 154 285509709586 = 1 ∧ iter 219 2569587386273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285509709586 ↔ P 2569587386273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 285509709586 ≠ iter k 2569587386273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1890: u = 93347 + 1890*524288 = 990997667, B = 570814656274, arrivals 136/231. -/
theorem cell18_arrivals :
    iter 136 570814656274 = 1 ∧ iter 231 5137331906465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570814656274 ↔ P 5137331906465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 570814656274 ≠ iter k 5137331906465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1890: u = 409824419 + 1890*452984832 = 856551156899, B = 493373466373906, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 493373466373906 = 1 ∧ iter 198 4440361197365153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493373466373906 ↔ P 4440361197365153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 154, value 118280. -/
theorem cell28_meet : iter 154 493373466373906 = iter 154 4440361197365153 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1890: [0, 8, 9, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2177362 ≠ iter k 19596257 ∧
    iter k 557625106 ≠ iter k 5018625953 ∧
    iter k 1115156242 ≠ iter k 10036406177 ∧
    iter k 4459753234 ≠ iter k 40137779105 ∧
    iter k 8922361618 ≠ iter k 80301254561 ∧
    iter k 285509709586 ≠ iter k 2569587386273 ∧
    iter k 570814656274 ≠ iter k 5137331906465 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1890
