set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1016.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1016, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1016 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1016.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1016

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










/-- Cell 0 at j = 1016: u = 0 + 1016*2 = 2032, B = 1170514, arrivals 182/152. -/
theorem cell0_arrivals :
    iter 182 1170514 = 1 ∧ iter 152 10534625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1170514 ↔ P 10534625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 1170514 = iter 181 10534625 := by
  decide +kernel
/-- Cell 1 at j = 1016: u = 1 + 1016*4 = 4065, B = 2341522, arrivals 69/88. -/
theorem cell1_arrivals :
    iter 69 2341522 = 1 ∧ iter 88 21073697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2341522 ↔ P 21073697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2341522 ≠ iter k 21073697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1016: u = 7 + 1016*8 = 8135, B = 4685842, arrivals 103/192. -/
theorem cell2_arrivals :
    iter 103 4685842 = 1 ∧ iter 192 42172577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4685842 ↔ P 42172577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4685842 ≠ iter k 42172577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1016: u = 11 + 1016*16 = 16267, B = 9369874, arrivals 120/136. -/
theorem cell3_arrivals :
    iter 120 9369874 = 1 ∧ iter 136 84328865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9369874 ↔ P 84328865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 9369874 = iter 135 84328865 := by
  decide +kernel
/-- Cell 4 at j = 1016: u = 19 + 1016*32 = 32531, B = 18737938, arrivals 137/167. -/
theorem cell4_arrivals :
    iter 137 18737938 = 1 ∧ iter 167 168641441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18737938 ↔ P 168641441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 18737938 = iter 166 168641441 := by
  decide +kernel
/-- Cell 5 at j = 1016: u = 3 + 1016*64 = 65027, B = 37455634, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 37455634 = 1 ∧ iter 138 337100705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37455634 ↔ P 337100705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 428105. -/
theorem cell5_meet : iter 54 37455634 = iter 54 337100705 := by
  decide +kernel
/-- Cell 6 at j = 1016: u = 99 + 1016*128 = 130147, B = 74964754, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 74964754 = 1 ∧ iter 139 674682785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74964754 ↔ P 674682785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 267446. -/
theorem cell6_meet : iter 43 74964754 = iter 43 674682785 := by
  decide +kernel
/-- Cell 7 at j = 1016: u = 35 + 1016*256 = 260131, B = 149835538, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 149835538 = 1 ∧ iter 108 1348519841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149835538 ↔ P 1348519841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15000473. -/
theorem cell7_meet : iter 16 149835538 = iter 16 1348519841 := by
  decide +kernel
/-- Cell 8 at j = 1016: u = 419 + 1016*512 = 520611, B = 299872018, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 299872018 = 1 ∧ iter 76 2698848161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299872018 ↔ P 2698848161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 22515797. -/
theorem cell8_meet : iter 18 299872018 = iter 18 2698848161 := by
  decide +kernel
/-- Cell 9 at j = 1016: u = 675 + 1016*1024 = 1041059, B = 599650066, arrivals 134/96. -/
theorem cell9_arrivals :
    iter 134 599650066 = 1 ∧ iter 96 5396850593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599650066 ↔ P 5396850593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 599650066 = iter 133 5396850593 := by
  decide +kernel
/-- Cell 10 at j = 1016: u = 163 + 1016*2048 = 2080931, B = 1198616338, arrivals 70/192. -/
theorem cell10_arrivals :
    iter 70 1198616338 = 1 ∧ iter 192 10787547041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198616338 ↔ P 10787547041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 1198616338 = iter 191 10787547041 := by
  decide +kernel
/-- Cell 11 at j = 1016: u = 1187 + 1016*4096 = 4162723, B = 2397728530, arrivals 98/101. -/
theorem cell11_arrivals :
    iter 98 2397728530 = 1 ∧ iter 101 21579556769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2397728530 ↔ P 21579556769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2397728530 ≠ iter k 21579556769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1016: u = 7331 + 1016*8192 = 8330403, B = 4798312210, arrivals 221/175. -/
theorem cell12_arrivals :
    iter 221 4798312210 = 1 ∧ iter 175 43184809889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4798312210 ↔ P 43184809889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 4798312210 = iter 220 43184809889 := by
  decide +kernel
/-- Cell 13 at j = 1016: u = 3235 + 1016*16384 = 16649379, B = 9590042386, arrivals 165/130. -/
theorem cell13_arrivals :
    iter 165 9590042386 = 1 ∧ iter 130 86310381473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9590042386 ↔ P 86310381473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9590042386 ≠ iter k 86310381473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1016: u = 11427 + 1016*32768 = 33303715, B = 19182939922, arrivals 204/115. -/
theorem cell14_arrivals :
    iter 204 19182939922 = 1 ∧ iter 115 172646459297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19182939922 ↔ P 172646459297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19182939922 ≠ iter k 172646459297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1016: u = 27811 + 1016*131072 = 133196963, B = 76721450770, arrivals 244/244. -/
theorem cell16_arrivals :
    iter 244 76721450770 = 1 ∧ iter 244 690493056929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76721450770 ↔ P 690493056929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 364949975. -/
theorem cell16_meet : iter 41 76721450770 = iter 41 690493056929 := by
  decide +kernel
/-- Cell 17 at j = 1016: u = 224419 + 1016*262144 = 266562723, B = 153540128530, arrivals 118/134. -/
theorem cell17_arrivals :
    iter 118 153540128530 = 1 ∧ iter 134 1381861156769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153540128530 ↔ P 1381861156769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 153540128530 = iter 133 1381861156769 := by
  decide +kernel
/-- Cell 18 at j = 1016: u = 93347 + 1016*524288 = 532769955, B = 306875494162, arrivals 208/208. -/
theorem cell18_arrivals :
    iter 208 306875494162 = 1 ∧ iter 208 2761879447457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306875494162 ↔ P 2761879447457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 776. -/
theorem cell18_meet : iter 130 306875494162 = iter 130 2761879447457 := by
  decide +kernel
/-- Cell 28 at j = 1016: u = 409824419 + 1016*452984832 = 460642413731, B = 265330030309138, arrivals 186/232. -/
theorem cell28_arrivals :
    iter 186 265330030309138 = 1 ∧ iter 232 2387970272782241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265330030309138 ↔ P 2387970272782241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 265330030309138 = iter 231 2387970272782241 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1016: [1, 2, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2341522 ≠ iter k 21073697 ∧
    iter k 4685842 ≠ iter k 42172577 ∧
    iter k 2397728530 ≠ iter k 21579556769 ∧
    iter k 9590042386 ≠ iter k 86310381473 ∧
    iter k 19182939922 ≠ iter k 172646459297 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1016
