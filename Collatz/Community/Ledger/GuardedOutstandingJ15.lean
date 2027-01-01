set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 15.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 15, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 15 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 15.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ15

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








/-- Cell 0 at j = 15: u = 0 + 15*2 = 30, B = 17362, arrivals 54/73. -/
theorem cell0_arrivals :
    iter 54 17362 = 1 ∧ iter 73 156257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17362 ↔ P 156257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 17362 ≠ iter k 156257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 15: u = 1 + 15*4 = 61, B = 35218, arrivals 36/55. -/
theorem cell1_arrivals :
    iter 36 35218 = 1 ∧ iter 55 316961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35218 ↔ P 316961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 35218 ≠ iter k 316961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 15: u = 7 + 15*8 = 127, B = 73234, arrivals 102/83. -/
theorem cell2_arrivals :
    iter 102 73234 = 1 ∧ iter 83 659105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73234 ↔ P 659105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 73234 ≠ iter k 659105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 15: u = 11 + 15*16 = 251, B = 144658, arrivals 84/49. -/
theorem cell3_arrivals :
    iter 84 144658 = 1 ∧ iter 49 1301921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144658 ↔ P 1301921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 144658 ≠ iter k 1301921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 15: u = 19 + 15*32 = 499, B = 287506, arrivals 66/96. -/
theorem cell4_arrivals :
    iter 66 287506 = 1 ∧ iter 96 2587553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287506 ↔ P 2587553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 287506 = iter 95 2587553 := by
  decide +kernel
/-- Cell 5 at j = 15: u = 3 + 15*64 = 963, B = 554770, arrivals 116/181. -/
theorem cell5_arrivals :
    iter 116 554770 = 1 ∧ iter 181 4992929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554770 ↔ P 4992929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 554770 ≠ iter k 4992929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 15: u = 99 + 15*128 = 2019, B = 1163026, arrivals 106/71. -/
theorem cell6_arrivals :
    iter 106 1163026 = 1 ∧ iter 71 10467233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163026 ↔ P 10467233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 1163026 ≠ iter k 10467233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 15: u = 35 + 15*256 = 3875, B = 2232082, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 2232082 = 1 ∧ iter 80 20088737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2232082 ↔ P 20088737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 502787. -/
theorem cell7_meet : iter 18 2232082 = iter 18 20088737 := by
  decide +kernel
/-- Cell 8 at j = 15: u = 419 + 15*512 = 8099, B = 4665106, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 4665106 = 1 ∧ iter 119 41985953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4665106 ↔ P 41985953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 105203. -/
theorem cell8_meet : iter 34 4665106 = iter 34 41985953 := by
  decide +kernel
/-- Cell 9 at j = 15: u = 675 + 15*1024 = 16035, B = 9236242, arrivals 82/82. -/
theorem cell9_arrivals :
    iter 82 9236242 = 1 ∧ iter 82 83126177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9236242 ↔ P 83126177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 131807. -/
theorem cell9_meet : iter 41 9236242 = iter 41 83126177 := by
  decide +kernel
/-- Cell 10 at j = 15: u = 163 + 15*2048 = 30883, B = 17788690, arrivals 64/97. -/
theorem cell10_arrivals :
    iter 64 17788690 = 1 ∧ iter 97 160098209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17788690 ↔ P 160098209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 17788690 ≠ iter k 160098209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 15: u = 1187 + 15*4096 = 62627, B = 36073234, arrivals 65/141. -/
theorem cell11_arrivals :
    iter 65 36073234 = 1 ∧ iter 141 324659105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36073234 ↔ P 324659105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 36073234 = iter 140 324659105 := by
  decide +kernel
/-- Cell 12 at j = 15: u = 7331 + 15*8192 = 130211, B = 75001618, arrivals 74/204. -/
theorem cell12_arrivals :
    iter 74 75001618 = 1 ∧ iter 204 675014561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75001618 ↔ P 675014561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 75001618 = iter 203 675014561 := by
  decide +kernel
/-- Cell 13 at j = 15: u = 3235 + 15*16384 = 248995, B = 143421202, arrivals 86/151. -/
theorem cell13_arrivals :
    iter 86 143421202 = 1 ∧ iter 151 1290790817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143421202 ↔ P 1290790817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 143421202 ≠ iter k 1290790817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 15: u = 11427 + 15*32768 = 502947, B = 289697554, arrivals 152/117. -/
theorem cell14_arrivals :
    iter 152 289697554 = 1 ∧ iter 117 2607277985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289697554 ↔ P 2607277985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 289697554 ≠ iter k 2607277985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 15: u = 27811 + 15*131072 = 1993891, B = 1148481298, arrivals 154/211. -/
theorem cell16_arrivals :
    iter 154 1148481298 = 1 ∧ iter 211 10336331681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148481298 ↔ P 10336331681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 1148481298 ≠ iter k 10336331681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 15: u = 224419 + 15*262144 = 4156579, B = 2394189586, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 2394189586 = 1 ∧ iter 155 21547706273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2394189586 ↔ P 21547706273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 949061. -/
theorem cell17_meet : iter 43 2394189586 = iter 43 21547706273 := by
  decide +kernel
/-- Cell 18 at j = 15: u = 93347 + 15*524288 = 7957667, B = 4583616274, arrivals 148/175. -/
theorem cell18_arrivals :
    iter 148 4583616274 = 1 ∧ iter 175 41252546465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4583616274 ↔ P 41252546465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 4583616274 ≠ iter k 41252546465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 15: u = 409824419 + 15*452984832 = 7204596899, B = 4149847813906, arrivals 150/188. -/
theorem cell28_arrivals :
    iter 150 4149847813906 = 1 ∧ iter 188 37348630325153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4149847813906 ↔ P 37348630325153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 187, value 2. -/
theorem cell28_meet : iter 187 4149847813906 = iter 187 37348630325153 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 15: [0, 1, 2, 3, 5, 6, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17362 ≠ iter k 156257 ∧
    iter k 35218 ≠ iter k 316961 ∧
    iter k 73234 ≠ iter k 659105 ∧
    iter k 144658 ≠ iter k 1301921 ∧
    iter k 554770 ≠ iter k 4992929 ∧
    iter k 1163026 ≠ iter k 10467233 ∧
    iter k 17788690 ≠ iter k 160098209 ∧
    iter k 143421202 ≠ iter k 1290790817 ∧
    iter k 289697554 ≠ iter k 2607277985 ∧
    iter k 1148481298 ≠ iter k 10336331681 ∧
    iter k 4583616274 ≠ iter k 41252546465 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ15
