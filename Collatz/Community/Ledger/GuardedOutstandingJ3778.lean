set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3778.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3778, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3778 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3778.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3778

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










/-- Cell 0 at j = 3778: u = 0 + 3778*2 = 7556, B = 4352338, arrivals 130/100. -/
theorem cell0_arrivals :
    iter 130 4352338 = 1 ∧ iter 100 39171041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4352338 ↔ P 39171041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4352338 = iter 129 39171041 := by
  decide +kernel
/-- Cell 1 at j = 3778: u = 1 + 3778*4 = 15113, B = 8705170, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8705170 = 1 ∧ iter 139 78346529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8705170 ↔ P 78346529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 20. -/
theorem cell1_meet : iter 133 8705170 = iter 133 78346529 := by
  decide +kernel
/-- Cell 2 at j = 3778: u = 7 + 3778*8 = 30231, B = 17413138, arrivals 121/140. -/
theorem cell2_arrivals :
    iter 121 17413138 = 1 ∧ iter 140 156718241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17413138 ↔ P 156718241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17413138 ≠ iter k 156718241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3778: u = 11 + 3778*16 = 60459, B = 34824466, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 34824466 = 1 ∧ iter 171 313420193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34824466 ↔ P 313420193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 1396127. -/
theorem cell3_meet : iter 30 34824466 = iter 30 313420193 := by
  decide +kernel
/-- Cell 4 at j = 3778: u = 19 + 3778*32 = 120915, B = 69647122, arrivals 142/123. -/
theorem cell4_arrivals :
    iter 142 69647122 = 1 ∧ iter 123 626824097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69647122 ↔ P 626824097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69647122 ≠ iter k 626824097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3778: u = 3 + 3778*64 = 241795, B = 139274002, arrivals 124/143. -/
theorem cell5_arrivals :
    iter 124 139274002 = 1 ∧ iter 143 1253466017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139274002 ↔ P 1253466017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 139274002 ≠ iter k 1253466017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3778: u = 99 + 3778*128 = 483683, B = 278601490, arrivals 125/182. -/
theorem cell6_arrivals :
    iter 125 278601490 = 1 ∧ iter 182 2507413409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278601490 ↔ P 2507413409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278601490 ≠ iter k 2507413409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3778: u = 35 + 3778*256 = 967203, B = 557109010, arrivals 107/183. -/
theorem cell7_arrivals :
    iter 107 557109010 = 1 ∧ iter 183 5013981089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557109010 ↔ P 5013981089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 557109010 = iter 182 5013981089 := by
  decide +kernel
/-- Cell 8 at j = 3778: u = 419 + 3778*512 = 1934755, B = 1114418962, arrivals 127/154. -/
theorem cell8_arrivals :
    iter 127 1114418962 = 1 ∧ iter 154 10029770657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114418962 ↔ P 10029770657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1114418962 ≠ iter k 10029770657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3778: u = 675 + 3778*1024 = 3869347, B = 2228743954, arrivals 204/131. -/
theorem cell9_arrivals :
    iter 204 2228743954 = 1 ∧ iter 131 20058695585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2228743954 ↔ P 20058695585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2228743954 ≠ iter k 20058695585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3778: u = 163 + 3778*2048 = 7737507, B = 4456804114, arrivals 140/129. -/
theorem cell10_arrivals :
    iter 140 4456804114 = 1 ∧ iter 129 40111237025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4456804114 ↔ P 40111237025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4456804114 ≠ iter k 40111237025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3778: u = 1187 + 3778*4096 = 15475875, B = 8914104082, arrivals 206/233. -/
theorem cell11_arrivals :
    iter 206 8914104082 = 1 ∧ iter 233 80226936737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8914104082 ↔ P 80226936737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8914104082 ≠ iter k 80226936737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3778: u = 7331 + 3778*8192 = 30956707, B = 17831063314, arrivals 150/188. -/
theorem cell12_arrivals :
    iter 150 17831063314 = 1 ∧ iter 188 160479569825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17831063314 ↔ P 160479569825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17831063314 = iter 187 160479569825 := by
  decide +kernel
/-- Cell 13 at j = 3778: u = 3235 + 3778*16384 = 61901987, B = 35655544594, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 35655544594 = 1 ∧ iter 197 320899901345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35655544594 ↔ P 320899901345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 4840742. -/
theorem cell13_meet : iter 81 35655544594 = iter 81 320899901345 := by
  decide +kernel
/-- Cell 14 at j = 3778: u = 11427 + 3778*32768 = 123808931, B = 71313944338, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 71313944338 = 1 ∧ iter 133 641825499041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71313944338 ↔ P 641825499041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 107333687. -/
theorem cell14_meet : iter 49 71313944338 = iter 49 641825499041 := by
  decide +kernel
/-- Cell 16 at j = 3778: u = 27811 + 3778*131072 = 495217827, B = 285245468434, arrivals 192/200. -/
theorem cell16_arrivals :
    iter 192 285245468434 = 1 ∧ iter 200 2567209215905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285245468434 ↔ P 2567209215905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 285245468434 = iter 199 2567209215905 := by
  decide +kernel
/-- Cell 17 at j = 3778: u = 224419 + 3778*262144 = 990604451, B = 570588163858, arrivals 136/139. -/
theorem cell17_arrivals :
    iter 136 570588163858 = 1 ∧ iter 139 5135293474721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570588163858 ↔ P 5135293474721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 570588163858 ≠ iter k 5135293474721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3778: u = 93347 + 3778*524288 = 1980853411, B = 1140971564818, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 1140971564818 = 1 ∧ iter 118 10268744083361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140971564818 ↔ P 10268744083361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 271676117. -/
theorem cell18_meet : iter 58 1140971564818 = iter 58 10268744083361 := by
  decide +kernel
/-- Cell 28 at j = 3778: u = 409824419 + 3778*452984832 = 1711786519715, B = 985989035355922, arrivals 256/180. -/
theorem cell28_arrivals :
    iter 256 985989035355922 = 1 ∧ iter 180 8873901318203297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985989035355922 ↔ P 8873901318203297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 985989035355922 = iter 255 8873901318203297 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3778: [2, 4, 5, 6, 8, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17413138 ≠ iter k 156718241 ∧
    iter k 69647122 ≠ iter k 626824097 ∧
    iter k 139274002 ≠ iter k 1253466017 ∧
    iter k 278601490 ≠ iter k 2507413409 ∧
    iter k 1114418962 ≠ iter k 10029770657 ∧
    iter k 2228743954 ≠ iter k 20058695585 ∧
    iter k 4456804114 ≠ iter k 40111237025 ∧
    iter k 8914104082 ≠ iter k 80226936737 ∧
    iter k 570588163858 ≠ iter k 5135293474721 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3778
