set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 124.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 124, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 124 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 124.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ124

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










/-- Cell 0 at j = 124: u = 0 + 124*2 = 248, B = 142930, arrivals 68/84. -/
theorem cell0_arrivals :
    iter 68 142930 = 1 ∧ iter 84 1286369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142930 ↔ P 1286369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 2. -/
theorem cell0_meet : iter 83 142930 = iter 83 1286369 := by
  decide +kernel
/-- Cell 1 at j = 124: u = 1 + 124*4 = 497, B = 286354, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 286354 = 1 ∧ iter 142 2577185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286354 ↔ P 2577185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 389. -/
theorem cell1_meet : iter 65 286354 = iter 65 2577185 := by
  decide +kernel
/-- Cell 2 at j = 124: u = 7 + 124*8 = 999, B = 575506, arrivals 124/70. -/
theorem cell2_arrivals :
    iter 124 575506 = 1 ∧ iter 70 5179553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575506 ↔ P 5179553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 575506 = iter 123 5179553 := by
  decide +kernel
/-- Cell 3 at j = 124: u = 11 + 124*16 = 1995, B = 1149202, arrivals 106/209. -/
theorem cell3_arrivals :
    iter 106 1149202 = 1 ∧ iter 209 10342817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149202 ↔ P 10342817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1149202 ≠ iter k 10342817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 124: u = 19 + 124*32 = 3987, B = 2296594, arrivals 72/80. -/
theorem cell4_arrivals :
    iter 72 2296594 = 1 ∧ iter 80 20669345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2296594 ↔ P 20669345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 79, value 2. -/
theorem cell4_meet : iter 79 2296594 = iter 79 20669345 := by
  decide +kernel
/-- Cell 5 at j = 124: u = 3 + 124*64 = 7939, B = 4572946, arrivals 154/165. -/
theorem cell5_arrivals :
    iter 154 4572946 = 1 ∧ iter 165 41156513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4572946 ↔ P 41156513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4572946 ≠ iter k 41156513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 124: u = 99 + 124*128 = 15971, B = 9199378, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 9199378 = 1 ∧ iter 147 82794401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9199378 ↔ P 82794401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 23051. -/
theorem cell6_meet : iter 34 9199378 = iter 34 82794401 := by
  decide +kernel
/-- Cell 7 at j = 124: u = 35 + 124*256 = 31779, B = 18304786, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 18304786 = 1 ∧ iter 167 164743073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18304786 ↔ P 164743073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1832546. -/
theorem cell7_meet : iter 16 18304786 = iter 16 164743073 := by
  decide +kernel
/-- Cell 8 at j = 124: u = 419 + 124*512 = 63907, B = 36810514, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 36810514 = 1 ∧ iter 76 331294625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36810514 ↔ P 331294625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 218630. -/
theorem cell8_meet : iter 28 36810514 = iter 28 331294625 := by
  decide +kernel
/-- Cell 9 at j = 124: u = 675 + 124*1024 = 127651, B = 73527058, arrivals 112/96. -/
theorem cell9_arrivals :
    iter 112 73527058 = 1 ∧ iter 96 661743521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73527058 ↔ P 661743521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 2. -/
theorem cell9_meet : iter 111 73527058 = iter 111 661743521 := by
  decide +kernel
/-- Cell 10 at j = 124: u = 163 + 124*2048 = 254115, B = 146370322, arrivals 78/189. -/
theorem cell10_arrivals :
    iter 78 146370322 = 1 ∧ iter 189 1317332897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146370322 ↔ P 1317332897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 146370322 ≠ iter k 1317332897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 124: u = 1187 + 124*4096 = 509091, B = 293236498, arrivals 95/171. -/
theorem cell11_arrivals :
    iter 95 293236498 = 1 ∧ iter 171 2639128481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293236498 ↔ P 2639128481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 293236498 = iter 170 2639128481 := by
  decide +kernel
/-- Cell 12 at j = 124: u = 7331 + 124*8192 = 1023139, B = 589328146, arrivals 80/80. -/
theorem cell12_arrivals :
    iter 80 589328146 = 1 ∧ iter 80 5303953313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589328146 ↔ P 5303953313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 578. -/
theorem cell12_meet : iter 58 589328146 = iter 58 5303953313 := by
  decide +kernel
/-- Cell 13 at j = 124: u = 3235 + 124*16384 = 2034851, B = 1172074258, arrivals 238/135. -/
theorem cell13_arrivals :
    iter 238 1172074258 = 1 ∧ iter 135 10548668321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172074258 ↔ P 10548668321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1172074258 ≠ iter k 10548668321 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 124: u = 11427 + 124*32768 = 4074659, B = 2347003666, arrivals 98/136. -/
theorem cell14_arrivals :
    iter 98 2347003666 = 1 ∧ iter 136 21123032993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2347003666 ↔ P 21123032993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 2347003666 = iter 135 21123032993 := by
  decide +kernel
/-- Cell 16 at j = 124: u = 27811 + 124*131072 = 16280739, B = 9377705746, arrivals 176/168. -/
theorem cell16_arrivals :
    iter 176 9377705746 = 1 ∧ iter 168 84399351713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9377705746 ↔ P 84399351713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 9377705746 = iter 175 84399351713 := by
  decide +kernel
/-- Cell 17 at j = 124: u = 224419 + 124*262144 = 32730275, B = 18852638482, arrivals 134/112. -/
theorem cell17_arrivals :
    iter 134 18852638482 = 1 ∧ iter 112 169673746337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18852638482 ↔ P 169673746337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 18852638482 = iter 133 169673746337 := by
  decide +kernel
/-- Cell 18 at j = 124: u = 93347 + 124*524288 = 65105059, B = 37500514066, arrivals 140/262. -/
theorem cell18_arrivals :
    iter 140 37500514066 = 1 ∧ iter 262 337504626593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37500514066 ↔ P 337504626593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 37500514066 = iter 261 337504626593 := by
  decide +kernel
/-- Cell 28 at j = 124: u = 409824419 + 124*452984832 = 56579943587, B = 32590047506194, arrivals 140/156. -/
theorem cell28_arrivals :
    iter 140 32590047506194 = 1 ∧ iter 156 293310427555745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32590047506194 ↔ P 293310427555745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 155, value 2. -/
theorem cell28_meet : iter 155 32590047506194 = iter 155 293310427555745 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 124: [3, 5, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1149202 ≠ iter k 10342817 ∧
    iter k 4572946 ≠ iter k 41156513 ∧
    iter k 146370322 ≠ iter k 1317332897 ∧
    iter k 1172074258 ≠ iter k 10548668321 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ124
