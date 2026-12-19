set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 555.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 555, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 555 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 555.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ555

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










/-- Cell 0 at j = 555: u = 0 + 555*2 = 1110, B = 639442, arrivals 140/224. -/
theorem cell0_arrivals :
    iter 140 639442 = 1 ∧ iter 224 5754977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639442 ↔ P 5754977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 223, value 2. -/
theorem cell0_meet : iter 223 639442 = iter 223 5754977 := by
  decide +kernel
/-- Cell 1 at j = 555: u = 1 + 555*4 = 2221, B = 1279378, arrivals 52/76. -/
theorem cell1_arrivals :
    iter 52 1279378 = 1 ∧ iter 76 11514401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1279378 ↔ P 11514401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 2. -/
theorem cell1_meet : iter 75 1279378 = iter 75 11514401 := by
  decide +kernel
/-- Cell 2 at j = 555: u = 7 + 555*8 = 4447, B = 2561554, arrivals 123/153. -/
theorem cell2_arrivals :
    iter 123 2561554 = 1 ∧ iter 153 23053985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2561554 ↔ P 23053985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 2561554 = iter 152 23053985 := by
  decide +kernel
/-- Cell 3 at j = 555: u = 11 + 555*16 = 8891, B = 5121298, arrivals 70/70. -/
theorem cell3_arrivals :
    iter 70 5121298 = 1 ∧ iter 70 46091681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5121298 ↔ P 46091681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 18272. -/
theorem cell3_meet : iter 43 5121298 = iter 43 46091681 := by
  decide +kernel
/-- Cell 4 at j = 555: u = 19 + 555*32 = 17779, B = 10240786, arrivals 71/163. -/
theorem cell4_arrivals :
    iter 71 10240786 = 1 ∧ iter 163 92167073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10240786 ↔ P 92167073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 10240786 = iter 162 92167073 := by
  decide +kernel
/-- Cell 5 at j = 555: u = 3 + 555*64 = 35523, B = 20461330, arrivals 137/80. -/
theorem cell5_arrivals :
    iter 137 20461330 = 1 ∧ iter 80 184151969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20461330 ↔ P 184151969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20461330 ≠ iter k 184151969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 555: u = 99 + 555*128 = 71139, B = 40976146, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 40976146 = 1 ∧ iter 157 368785313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40976146 ↔ P 368785313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 1946963. -/
theorem cell6_meet : iter 25 40976146 = iter 25 368785313 := by
  decide +kernel
/-- Cell 7 at j = 555: u = 35 + 555*256 = 142115, B = 81858322, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 81858322 = 1 ∧ iter 120 736724897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81858322 ↔ P 736724897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 41487572. -/
theorem cell7_meet : iter 20 81858322 = iter 20 736724897 := by
  decide +kernel
/-- Cell 8 at j = 555: u = 419 + 555*512 = 284579, B = 163917586, arrivals 75/159. -/
theorem cell8_arrivals :
    iter 75 163917586 = 1 ∧ iter 159 1475258273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163917586 ↔ P 1475258273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 163917586 = iter 158 1475258273 := by
  decide +kernel
/-- Cell 9 at j = 555: u = 675 + 555*1024 = 568995, B = 327741202, arrivals 92/141. -/
theorem cell9_arrivals :
    iter 92 327741202 = 1 ∧ iter 141 2949670817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327741202 ↔ P 2949670817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 327741202 ≠ iter k 2949670817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 555: u = 163 + 555*2048 = 1136803, B = 654798610, arrivals 169/123. -/
theorem cell10_arrivals :
    iter 169 654798610 = 1 ∧ iter 123 5893187489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654798610 ↔ P 5893187489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 654798610 = iter 168 5893187489 := by
  decide +kernel
/-- Cell 11 at j = 555: u = 1187 + 555*4096 = 2274467, B = 1310093074, arrivals 124/235. -/
theorem cell11_arrivals :
    iter 124 1310093074 = 1 ∧ iter 235 11790837665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1310093074 ↔ P 11790837665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1310093074 ≠ iter k 11790837665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 555: u = 7331 + 555*8192 = 4553891, B = 2623041298, arrivals 147/163. -/
theorem cell12_arrivals :
    iter 147 2623041298 = 1 ∧ iter 163 23607371681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2623041298 ↔ P 23607371681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 2623041298 = iter 162 23607371681 := by
  decide +kernel
/-- Cell 13 at j = 555: u = 3235 + 555*16384 = 9096355, B = 5239500562, arrivals 153/164. -/
theorem cell13_arrivals :
    iter 153 5239500562 = 1 ∧ iter 164 47155505057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5239500562 ↔ P 47155505057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5239500562 ≠ iter k 47155505057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 555: u = 11427 + 555*32768 = 18197667, B = 10481856274, arrivals 127/146. -/
theorem cell14_arrivals :
    iter 127 10481856274 = 1 ∧ iter 146 94336706465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10481856274 ↔ P 94336706465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10481856274 ≠ iter k 94336706465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 555: u = 27811 + 555*131072 = 72772771, B = 41917116178, arrivals 194/167. -/
theorem cell16_arrivals :
    iter 194 41917116178 = 1 ∧ iter 167 377254045601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41917116178 ↔ P 377254045601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 41917116178 ≠ iter k 377254045601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 555: u = 224419 + 555*262144 = 145714339, B = 83931459346, arrivals 138/152. -/
theorem cell17_arrivals :
    iter 138 83931459346 = 1 ∧ iter 152 755383134113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83931459346 ↔ P 755383134113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 151, value 2. -/
theorem cell17_meet : iter 151 83931459346 = iter 151 755383134113 := by
  decide +kernel
/-- Cell 18 at j = 555: u = 93347 + 555*524288 = 291073187, B = 167658155794, arrivals 158/223. -/
theorem cell18_arrivals :
    iter 158 167658155794 = 1 ∧ iter 223 1508923402145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167658155794 ↔ P 1508923402145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 167658155794 ≠ iter k 1508923402145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 555: u = 409824419 + 555*452984832 = 251816406179, B = 145046249959186, arrivals 312/312. -/
theorem cell28_arrivals :
    iter 312 145046249959186 = 1 ∧ iter 312 1305416249632673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145046249959186 ↔ P 1305416249632673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 7674862961. -/
theorem cell28_meet : iter 57 145046249959186 = iter 57 1305416249632673 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 555: [5, 9, 11, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20461330 ≠ iter k 184151969 ∧
    iter k 327741202 ≠ iter k 2949670817 ∧
    iter k 1310093074 ≠ iter k 11790837665 ∧
    iter k 5239500562 ≠ iter k 47155505057 ∧
    iter k 10481856274 ≠ iter k 94336706465 ∧
    iter k 41917116178 ≠ iter k 377254045601 ∧
    iter k 167658155794 ≠ iter k 1508923402145 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ555
