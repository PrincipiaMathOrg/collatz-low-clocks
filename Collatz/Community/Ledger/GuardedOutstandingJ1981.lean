set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1981.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1981, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1981 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1981.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1981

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










/-- Cell 0 at j = 1981: u = 0 + 1981*2 = 3962, B = 2282194, arrivals 72/80. -/
theorem cell0_arrivals :
    iter 72 2282194 = 1 ∧ iter 80 20539745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2282194 ↔ P 20539745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 79, value 2. -/
theorem cell0_meet : iter 79 2282194 = iter 79 20539745 := by
  decide +kernel
/-- Cell 1 at j = 1981: u = 1 + 1981*4 = 7925, B = 4564882, arrivals 89/173. -/
theorem cell1_arrivals :
    iter 89 4564882 = 1 ∧ iter 173 41083937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4564882 ↔ P 41083937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 4564882 = iter 172 41083937 := by
  decide +kernel
/-- Cell 2 at j = 1981: u = 7 + 1981*8 = 15855, B = 9132562, arrivals 58/158. -/
theorem cell2_arrivals :
    iter 58 9132562 = 1 ∧ iter 158 82193057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9132562 ↔ P 82193057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 157, value 2. -/
theorem cell2_meet : iter 157 9132562 = iter 157 82193057 := by
  decide +kernel
/-- Cell 3 at j = 1981: u = 11 + 1981*16 = 31707, B = 18263314, arrivals 48/113. -/
theorem cell3_arrivals :
    iter 48 18263314 = 1 ∧ iter 113 164369825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18263314 ↔ P 164369825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18263314 ≠ iter k 164369825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1981: u = 19 + 1981*32 = 63411, B = 36524818, arrivals 187/111. -/
theorem cell4_arrivals :
    iter 187 36524818 = 1 ∧ iter 111 328723361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36524818 ↔ P 328723361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 36524818 = iter 186 328723361 := by
  decide +kernel
/-- Cell 5 at j = 1981: u = 3 + 1981*64 = 126787, B = 73029394, arrivals 85/131. -/
theorem cell5_arrivals :
    iter 85 73029394 = 1 ∧ iter 131 657264545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73029394 ↔ P 657264545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 73029394 = iter 130 657264545 := by
  decide +kernel
/-- Cell 6 at j = 1981: u = 99 + 1981*128 = 253667, B = 146112274, arrivals 51/178. -/
theorem cell6_arrivals :
    iter 51 146112274 = 1 ∧ iter 178 1315010465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146112274 ↔ P 1315010465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146112274 ≠ iter k 1315010465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1981: u = 35 + 1981*256 = 507171, B = 292130578, arrivals 63/63. -/
theorem cell7_arrivals :
    iter 63 292130578 = 1 ∧ iter 63 2629175201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292130578 ↔ P 2629175201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 6169088. -/
theorem cell7_meet : iter 23 292130578 = iter 23 2629175201 := by
  decide +kernel
/-- Cell 8 at j = 1981: u = 419 + 1981*512 = 1014691, B = 584462098, arrivals 145/118. -/
theorem cell8_arrivals :
    iter 145 584462098 = 1 ∧ iter 118 5260158881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584462098 ↔ P 5260158881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 584462098 ≠ iter k 5260158881 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1981: u = 675 + 1981*1024 = 2029219, B = 1168830226, arrivals 81/81. -/
theorem cell9_arrivals :
    iter 81 1168830226 = 1 ∧ iter 81 10519472033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168830226 ↔ P 10519472033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 9256070. -/
theorem cell9_meet : iter 26 1168830226 = iter 26 10519472033 := by
  decide +kernel
/-- Cell 10 at j = 1981: u = 163 + 1981*2048 = 4057251, B = 2336976658, arrivals 182/182. -/
theorem cell10_arrivals :
    iter 182 2336976658 = 1 ∧ iter 182 21032789921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2336976658 ↔ P 21032789921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 8337431. -/
theorem cell10_meet : iter 43 2336976658 = iter 43 21032789921 := by
  decide +kernel
/-- Cell 11 at j = 1981: u = 1187 + 1981*4096 = 8115363, B = 4674449170, arrivals 175/156. -/
theorem cell11_arrivals :
    iter 175 4674449170 = 1 ∧ iter 156 42070042529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4674449170 ↔ P 42070042529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4674449170 ≠ iter k 42070042529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1981: u = 7331 + 1981*8192 = 16235683, B = 9351753490, arrivals 84/168. -/
theorem cell12_arrivals :
    iter 84 9351753490 = 1 ∧ iter 168 84165781409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9351753490 ↔ P 84165781409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 9351753490 = iter 167 84165781409 := by
  decide +kernel
/-- Cell 13 at j = 1981: u = 3235 + 1981*16384 = 32459939, B = 18696924946, arrivals 185/158. -/
theorem cell13_arrivals :
    iter 185 18696924946 = 1 ∧ iter 158 168272324513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18696924946 ↔ P 168272324513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18696924946 ≠ iter k 168272324513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1981: u = 11427 + 1981*32768 = 64924835, B = 37396705042, arrivals 140/159. -/
theorem cell14_arrivals :
    iter 140 37396705042 = 1 ∧ iter 159 336570345377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37396705042 ↔ P 336570345377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37396705042 ≠ iter k 336570345377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1981: u = 27811 + 1981*131072 = 259681443, B = 149576511250, arrivals 96/126. -/
theorem cell16_arrivals :
    iter 96 149576511250 = 1 ∧ iter 126 1346188601249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149576511250 ↔ P 1346188601249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 125, value 2. -/
theorem cell16_meet : iter 125 149576511250 = iter 125 1346188601249 := by
  decide +kernel
/-- Cell 17 at j = 1981: u = 224419 + 1981*262144 = 519531683, B = 299250249490, arrivals 154/200. -/
theorem cell17_arrivals :
    iter 154 299250249490 = 1 ∧ iter 200 2693252245409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299250249490 ↔ P 2693252245409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 299250249490 = iter 199 2693252245409 := by
  decide +kernel
/-- Cell 18 at j = 1981: u = 93347 + 1981*524288 = 1038707875, B = 598295736082, arrivals 190/109. -/
theorem cell18_arrivals :
    iter 190 598295736082 = 1 ∧ iter 109 5384661624737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598295736082 ↔ P 5384661624737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 598295736082 ≠ iter k 5384661624737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1981: u = 409824419 + 1981*452984832 = 897772776611, B = 517117119328018, arrivals 263/290. -/
theorem cell28_arrivals :
    iter 263 517117119328018 = 1 ∧ iter 290 4654054073952161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517117119328018 ↔ P 4654054073952161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 517117119328018 ≠ iter k 4654054073952161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1981: [3, 6, 8, 11, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18263314 ≠ iter k 164369825 ∧
    iter k 146112274 ≠ iter k 1315010465 ∧
    iter k 584462098 ≠ iter k 5260158881 ∧
    iter k 4674449170 ≠ iter k 42070042529 ∧
    iter k 18696924946 ≠ iter k 168272324513 ∧
    iter k 37396705042 ≠ iter k 336570345377 ∧
    iter k 598295736082 ≠ iter k 5384661624737 ∧
    iter k 517117119328018 ≠ iter k 4654054073952161 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1981
