set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 523.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 523, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 523 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 523.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ523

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










/-- Cell 0 at j = 523: u = 0 + 523*2 = 1046, B = 602578, arrivals 78/132. -/
theorem cell0_arrivals :
    iter 78 602578 = 1 ∧ iter 132 5423201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602578 ↔ P 5423201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 602578 = iter 131 5423201 := by
  decide +kernel
/-- Cell 1 at j = 523: u = 1 + 523*4 = 2093, B = 1205650, arrivals 171/125. -/
theorem cell1_arrivals :
    iter 171 1205650 = 1 ∧ iter 125 10850849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205650 ↔ P 10850849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 170, value 2. -/
theorem cell1_meet : iter 170 1205650 = iter 170 10850849 := by
  decide +kernel
/-- Cell 2 at j = 523: u = 7 + 523*8 = 4191, B = 2414098, arrivals 80/96. -/
theorem cell2_arrivals :
    iter 80 2414098 = 1 ∧ iter 96 21726881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2414098 ↔ P 21726881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 2414098 = iter 95 21726881 := by
  decide +kernel
/-- Cell 3 at j = 523: u = 11 + 523*16 = 8379, B = 4826386, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 4826386 = 1 ∧ iter 97 43437473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4826386 ↔ P 43437473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 2045. -/
theorem cell3_meet : iter 54 4826386 = iter 54 43437473 := by
  decide +kernel
/-- Cell 4 at j = 523: u = 19 + 523*32 = 16755, B = 9650962, arrivals 52/136. -/
theorem cell4_arrivals :
    iter 52 9650962 = 1 ∧ iter 136 86858657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9650962 ↔ P 86858657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 135, value 2. -/
theorem cell4_meet : iter 135 9650962 = iter 135 86858657 := by
  decide +kernel
/-- Cell 5 at j = 523: u = 3 + 523*64 = 33475, B = 19281682, arrivals 91/91. -/
theorem cell5_arrivals :
    iter 91 19281682 = 1 ∧ iter 91 173535137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19281682 ↔ P 173535137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 434819. -/
theorem cell5_meet : iter 34 19281682 = iter 34 173535137 := by
  decide +kernel
/-- Cell 6 at j = 523: u = 99 + 523*128 = 67043, B = 38616850, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 38616850 = 1 ∧ iter 119 347551649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38616850 ↔ P 347551649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 8849. -/
theorem cell6_meet : iter 85 38616850 = iter 85 347551649 := by
  decide +kernel
/-- Cell 7 at j = 523: u = 35 + 523*256 = 133923, B = 77139730, arrivals 139/69. -/
theorem cell7_arrivals :
    iter 139 77139730 = 1 ∧ iter 69 694257569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77139730 ↔ P 694257569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 138, value 2. -/
theorem cell7_meet : iter 138 77139730 = iter 138 694257569 := by
  decide +kernel
/-- Cell 8 at j = 523: u = 419 + 523*512 = 268195, B = 154480402, arrivals 132/102. -/
theorem cell8_arrivals :
    iter 132 154480402 = 1 ∧ iter 102 1390323617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154480402 ↔ P 1390323617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 154480402 = iter 131 1390323617 := by
  decide +kernel
/-- Cell 9 at j = 523: u = 675 + 523*1024 = 536227, B = 308866834, arrivals 103/160. -/
theorem cell9_arrivals :
    iter 103 308866834 = 1 ∧ iter 160 2779801505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308866834 ↔ P 2779801505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 308866834 ≠ iter k 2779801505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 523: u = 163 + 523*2048 = 1071267, B = 617049874, arrivals 161/161. -/
theorem cell10_arrivals :
    iter 161 617049874 = 1 ∧ iter 161 5553448865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617049874 ↔ P 5553448865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 6604193. -/
theorem cell10_meet : iter 43 617049874 = iter 43 5553448865 := by
  decide +kernel
/-- Cell 11 at j = 523: u = 1187 + 523*4096 = 2143395, B = 1234595602, arrivals 162/162. -/
theorem cell11_arrivals :
    iter 162 1234595602 = 1 ∧ iter 162 11111360417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234595602 ↔ P 11111360417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 8809121. -/
theorem cell11_meet : iter 42 1234595602 = iter 42 11111360417 := by
  decide +kernel
/-- Cell 12 at j = 523: u = 7331 + 523*8192 = 4291747, B = 2472046354, arrivals 125/125. -/
theorem cell12_arrivals :
    iter 125 2472046354 = 1 ∧ iter 125 22248417185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2472046354 ↔ P 22248417185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 34, value 6194081. -/
theorem cell12_meet : iter 34 2472046354 = iter 34 22248417185 := by
  decide +kernel
/-- Cell 13 at j = 523: u = 3235 + 523*16384 = 8572067, B = 4937510674, arrivals 183/159. -/
theorem cell13_arrivals :
    iter 183 4937510674 = 1 ∧ iter 159 44437596065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4937510674 ↔ P 44437596065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 4937510674 = iter 182 44437596065 := by
  decide +kernel
/-- Cell 14 at j = 523: u = 11427 + 523*32768 = 17149091, B = 9877876498, arrivals 195/108. -/
theorem cell14_arrivals :
    iter 195 9877876498 = 1 ∧ iter 108 88900888481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9877876498 ↔ P 88900888481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9877876498 ≠ iter k 88900888481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 523: u = 27811 + 523*131072 = 68578467, B = 39501197074, arrivals 167/102. -/
theorem cell16_arrivals :
    iter 167 39501197074 = 1 ∧ iter 102 355510773665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39501197074 ↔ P 355510773665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 39501197074 ≠ iter k 355510773665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 523: u = 224419 + 523*262144 = 137325731, B = 79099621138, arrivals 168/149. -/
theorem cell17_arrivals :
    iter 168 79099621138 = 1 ∧ iter 149 711896590241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79099621138 ↔ P 711896590241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 79099621138 ≠ iter k 711896590241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 523: u = 93347 + 523*524288 = 274295971, B = 157994479378, arrivals 188/196. -/
theorem cell18_arrivals :
    iter 188 157994479378 = 1 ∧ iter 196 1421950314401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157994479378 ↔ P 1421950314401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 157994479378 = iter 195 1421950314401 := by
  decide +kernel
/-- Cell 28 at j = 523: u = 409824419 + 523*452984832 = 237320891555, B = 136696833535762, arrivals 158/155. -/
theorem cell28_arrivals :
    iter 158 136696833535762 = 1 ∧ iter 155 1230271501821857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136696833535762 ↔ P 1230271501821857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 136696833535762 ≠ iter k 1230271501821857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 523: [9, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 308866834 ≠ iter k 2779801505 ∧
    iter k 9877876498 ≠ iter k 88900888481 ∧
    iter k 39501197074 ≠ iter k 355510773665 ∧
    iter k 79099621138 ≠ iter k 711896590241 ∧
    iter k 136696833535762 ≠ iter k 1230271501821857 :=
  ⟨cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ523
