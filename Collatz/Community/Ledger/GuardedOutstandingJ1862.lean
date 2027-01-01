set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1862.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1862, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1862 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1862.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1862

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










/-- Cell 0 at j = 1862: u = 0 + 1862*2 = 3724, B = 2145106, arrivals 156/156. -/
theorem cell0_arrivals :
    iter 156 2145106 = 1 ∧ iter 156 19305953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2145106 ↔ P 19305953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 229331. -/
theorem cell0_meet : iter 27 2145106 = iter 27 19305953 := by
  decide +kernel
/-- Cell 1 at j = 1862: u = 1 + 1862*4 = 7449, B = 4290706, arrivals 157/54. -/
theorem cell1_arrivals :
    iter 157 4290706 = 1 ∧ iter 54 38616353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4290706 ↔ P 38616353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4290706 ≠ iter k 38616353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1862: u = 7 + 1862*8 = 14903, B = 8584210, arrivals 120/101. -/
theorem cell2_arrivals :
    iter 120 8584210 = 1 ∧ iter 101 77257889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8584210 ↔ P 77257889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8584210 ≠ iter k 77257889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1862: u = 11 + 1862*16 = 29803, B = 17166610, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 17166610 = 1 ∧ iter 151 154499489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17166610 ↔ P 154499489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 2446991. -/
theorem cell3_meet : iter 25 17166610 = iter 25 154499489 := by
  decide +kernel
/-- Cell 4 at j = 1862: u = 19 + 1862*32 = 59603, B = 34331410, arrivals 87/160. -/
theorem cell4_arrivals :
    iter 87 34331410 = 1 ∧ iter 160 308982689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34331410 ↔ P 308982689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34331410 ≠ iter k 308982689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1862: u = 3 + 1862*64 = 119171, B = 68642578, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 68642578 = 1 ∧ iter 104 617783201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68642578 ↔ P 617783201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 4348694. -/
theorem cell5_meet : iter 23 68642578 = iter 23 617783201 := by
  decide +kernel
/-- Cell 6 at j = 1862: u = 99 + 1862*128 = 238435, B = 137338642, arrivals 154/124. -/
theorem cell6_arrivals :
    iter 154 137338642 = 1 ∧ iter 124 1236047777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137338642 ↔ P 1236047777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 137338642 = iter 153 1236047777 := by
  decide +kernel
/-- Cell 7 at j = 1862: u = 35 + 1862*256 = 476707, B = 274583314, arrivals 106/60. -/
theorem cell7_arrivals :
    iter 106 274583314 = 1 ∧ iter 60 2471249825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274583314 ↔ P 2471249825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 105, value 2. -/
theorem cell7_meet : iter 105 274583314 = iter 105 2471249825 := by
  decide +kernel
/-- Cell 8 at j = 1862: u = 419 + 1862*512 = 953763, B = 549367570, arrivals 107/145. -/
theorem cell8_arrivals :
    iter 107 549367570 = 1 ∧ iter 145 4944308129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549367570 ↔ P 4944308129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 144, value 2. -/
theorem cell8_meet : iter 144 549367570 = iter 144 4944308129 := by
  decide +kernel
/-- Cell 9 at j = 1862: u = 675 + 1862*1024 = 1907363, B = 1098641170, arrivals 127/211. -/
theorem cell9_arrivals :
    iter 127 1098641170 = 1 ∧ iter 211 9887770529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098641170 ↔ P 9887770529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 210, value 2. -/
theorem cell9_meet : iter 210 1098641170 = iter 210 9887770529 := by
  decide +kernel
/-- Cell 10 at j = 1862: u = 163 + 1862*2048 = 3813539, B = 2196598546, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 2196598546 = 1 ∧ iter 109 19769386913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2196598546 ↔ P 19769386913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 2153. -/
theorem cell10_meet : iter 58 2196598546 = iter 58 19769386913 := by
  decide +kernel
/-- Cell 11 at j = 1862: u = 1187 + 1862*4096 = 7627939, B = 4393692946, arrivals 110/224. -/
theorem cell11_arrivals :
    iter 110 4393692946 = 1 ∧ iter 224 39543236513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4393692946 ↔ P 39543236513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 223, value 2. -/
theorem cell11_meet : iter 223 4393692946 = iter 223 39543236513 := by
  decide +kernel
/-- Cell 12 at j = 1862: u = 7331 + 1862*8192 = 15260835, B = 8790241042, arrivals 152/187. -/
theorem cell12_arrivals :
    iter 152 8790241042 = 1 ∧ iter 187 79112169377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8790241042 ↔ P 79112169377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8790241042 ≠ iter k 79112169377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1862: u = 3235 + 1862*16384 = 30510243, B = 17573900050, arrivals 150/150. -/
theorem cell13_arrivals :
    iter 150 17573900050 = 1 ∧ iter 150 158165100449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17573900050 ↔ P 158165100449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 10631. -/
theorem cell13_meet : iter 111 17573900050 = iter 111 158165100449 := by
  decide +kernel
/-- Cell 14 at j = 1862: u = 11427 + 1862*32768 = 61025443, B = 35150655250, arrivals 170/227. -/
theorem cell14_arrivals :
    iter 170 35150655250 = 1 ∧ iter 227 316355897249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35150655250 ↔ P 316355897249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35150655250 ≠ iter k 316355897249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1862: u = 27811 + 1862*131072 = 244083875, B = 140592312082, arrivals 210/153. -/
theorem cell16_arrivals :
    iter 210 140592312082 = 1 ∧ iter 153 1265330808737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140592312082 ↔ P 1265330808737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 140592312082 ≠ iter k 1265330808737 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1862: u = 224419 + 1862*262144 = 488336547, B = 281281851154, arrivals 135/157. -/
theorem cell17_arrivals :
    iter 135 281281851154 = 1 ∧ iter 157 2531536660385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281281851154 ↔ P 2531536660385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 281281851154 = iter 156 2531536660385 := by
  decide +kernel
/-- Cell 18 at j = 1862: u = 93347 + 1862*524288 = 976317603, B = 562358939410, arrivals 174/109. -/
theorem cell18_arrivals :
    iter 174 562358939410 = 1 ∧ iter 109 5061230454689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562358939410 ↔ P 5061230454689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 562358939410 ≠ iter k 5061230454689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1862: u = 409824419 + 1862*452984832 = 843867581603, B = 486067727003410, arrivals 198/225. -/
theorem cell28_arrivals :
    iter 198 486067727003410 = 1 ∧ iter 225 4374609543030689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486067727003410 ↔ P 4374609543030689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 486067727003410 ≠ iter k 4374609543030689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1862: [1, 2, 4, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4290706 ≠ iter k 38616353 ∧
    iter k 8584210 ≠ iter k 77257889 ∧
    iter k 34331410 ≠ iter k 308982689 ∧
    iter k 8790241042 ≠ iter k 79112169377 ∧
    iter k 35150655250 ≠ iter k 316355897249 ∧
    iter k 140592312082 ≠ iter k 1265330808737 ∧
    iter k 562358939410 ≠ iter k 5061230454689 ∧
    iter k 486067727003410 ≠ iter k 4374609543030689 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1862
