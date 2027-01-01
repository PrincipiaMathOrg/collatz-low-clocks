set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 599.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 599, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 599 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 599.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ599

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










/-- Cell 0 at j = 599: u = 0 + 599*2 = 1198, B = 690130, arrivals 91/56. -/
theorem cell0_arrivals :
    iter 91 690130 = 1 ∧ iter 56 6211169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690130 ↔ P 6211169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 690130 ≠ iter k 6211169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 599: u = 1 + 599*4 = 2397, B = 1380754, arrivals 168/92. -/
theorem cell1_arrivals :
    iter 168 1380754 = 1 ∧ iter 92 12426785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1380754 ↔ P 12426785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 167, value 2. -/
theorem cell1_meet : iter 167 1380754 = iter 167 12426785 := by
  decide +kernel
/-- Cell 2 at j = 599: u = 7 + 599*8 = 4799, B = 2764306, arrivals 104/107. -/
theorem cell2_arrivals :
    iter 104 2764306 = 1 ∧ iter 107 24878753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2764306 ↔ P 24878753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2764306 ≠ iter k 24878753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 599: u = 11 + 599*16 = 9595, B = 5526802, arrivals 75/132. -/
theorem cell3_arrivals :
    iter 75 5526802 = 1 ∧ iter 132 49741217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5526802 ↔ P 49741217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5526802 ≠ iter k 49741217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 599: u = 19 + 599*32 = 19187, B = 11051794, arrivals 133/236. -/
theorem cell4_arrivals :
    iter 133 11051794 = 1 ∧ iter 236 99466145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11051794 ↔ P 99466145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11051794 ≠ iter k 99466145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 599: u = 3 + 599*64 = 38339, B = 22083346, arrivals 134/172. -/
theorem cell5_arrivals :
    iter 134 22083346 = 1 ∧ iter 172 198750113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22083346 ↔ P 198750113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 22083346 = iter 171 198750113 := by
  decide +kernel
/-- Cell 6 at j = 599: u = 99 + 599*128 = 76771, B = 44220178, arrivals 116/181. -/
theorem cell6_arrivals :
    iter 116 44220178 = 1 ∧ iter 181 397981601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44220178 ↔ P 397981601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 44220178 ≠ iter k 397981601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 599: u = 35 + 599*256 = 153379, B = 88346386, arrivals 155/98. -/
theorem cell7_arrivals :
    iter 155 88346386 = 1 ∧ iter 98 795117473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88346386 ↔ P 795117473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 88346386 ≠ iter k 795117473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 599: u = 419 + 599*512 = 307107, B = 176893714, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 176893714 = 1 ∧ iter 91 1592043425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176893714 ↔ P 1592043425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 46748. -/
theorem cell8_meet : iter 42 176893714 = iter 42 1592043425 := by
  decide +kernel
/-- Cell 9 at j = 599: u = 675 + 599*1024 = 614051, B = 353693458, arrivals 130/92. -/
theorem cell9_arrivals :
    iter 130 353693458 = 1 ∧ iter 92 3183241121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353693458 ↔ P 3183241121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 353693458 = iter 129 3183241121 := by
  decide +kernel
/-- Cell 10 at j = 599: u = 163 + 599*2048 = 1226915, B = 706703122, arrivals 101/101. -/
theorem cell10_arrivals :
    iter 101 706703122 = 1 ∧ iter 101 6360328097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706703122 ↔ P 6360328097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 209. -/
theorem cell10_meet : iter 74 706703122 = iter 74 6360328097 := by
  decide +kernel
/-- Cell 11 at j = 599: u = 1187 + 599*4096 = 2454691, B = 1413902098, arrivals 132/205. -/
theorem cell11_arrivals :
    iter 132 1413902098 = 1 ∧ iter 205 12725118881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1413902098 ↔ P 12725118881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1413902098 ≠ iter k 12725118881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 599: u = 7331 + 599*8192 = 4914339, B = 2830659346, arrivals 179/141. -/
theorem cell12_arrivals :
    iter 179 2830659346 = 1 ∧ iter 141 25475934113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2830659346 ↔ P 25475934113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 2830659346 = iter 178 25475934113 := by
  decide +kernel
/-- Cell 13 at j = 599: u = 3235 + 599*16384 = 9817251, B = 5654736658, arrivals 207/226. -/
theorem cell13_arrivals :
    iter 207 5654736658 = 1 ∧ iter 226 50892629921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5654736658 ↔ P 50892629921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5654736658 ≠ iter k 50892629921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 599: u = 11427 + 599*32768 = 19639459, B = 11312328466, arrivals 105/227. -/
theorem cell14_arrivals :
    iter 105 11312328466 = 1 ∧ iter 227 101810956193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11312328466 ↔ P 101810956193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 11312328466 = iter 226 101810956193 := by
  decide +kernel
/-- Cell 16 at j = 599: u = 27811 + 599*131072 = 78539939, B = 45239004946, arrivals 210/210. -/
theorem cell16_arrivals :
    iter 210 45239004946 = 1 ∧ iter 210 407151044513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45239004946 ↔ P 407151044513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 84, value 9479. -/
theorem cell16_meet : iter 84 45239004946 = iter 84 407151044513 := by
  decide +kernel
/-- Cell 17 at j = 599: u = 224419 + 599*262144 = 157248675, B = 90575236882, arrivals 119/157. -/
theorem cell17_arrivals :
    iter 119 90575236882 = 1 ∧ iter 157 815177131937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90575236882 ↔ P 815177131937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 90575236882 = iter 156 815177131937 := by
  decide +kernel
/-- Cell 18 at j = 599: u = 93347 + 599*524288 = 314141859, B = 180945710866, arrivals 212/277. -/
theorem cell18_arrivals :
    iter 212 180945710866 = 1 ∧ iter 277 1628511397793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180945710866 ↔ P 1628511397793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 180945710866 ≠ iter k 1628511397793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 599: u = 409824419 + 599*452984832 = 271747738787, B = 156526697541394, arrivals 320/320. -/
theorem cell28_arrivals :
    iter 320 156526697541394 = 1 ∧ iter 320 1408740277872545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156526697541394 ↔ P 1408740277872545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 82729888670. -/
theorem cell28_meet : iter 41 156526697541394 = iter 41 1408740277872545 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 599: [0, 2, 3, 4, 6, 7, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 690130 ≠ iter k 6211169 ∧
    iter k 2764306 ≠ iter k 24878753 ∧
    iter k 5526802 ≠ iter k 49741217 ∧
    iter k 11051794 ≠ iter k 99466145 ∧
    iter k 44220178 ≠ iter k 397981601 ∧
    iter k 88346386 ≠ iter k 795117473 ∧
    iter k 1413902098 ≠ iter k 12725118881 ∧
    iter k 5654736658 ≠ iter k 50892629921 ∧
    iter k 180945710866 ≠ iter k 1628511397793 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ599
