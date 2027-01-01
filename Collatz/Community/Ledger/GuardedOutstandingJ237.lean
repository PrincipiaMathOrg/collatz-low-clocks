set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 237.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 237, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 237 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 237.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ237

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










/-- Cell 0 at j = 237: u = 0 + 237*2 = 474, B = 273106, arrivals 115/134. -/
theorem cell0_arrivals :
    iter 115 273106 = 1 ∧ iter 134 2457953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273106 ↔ P 2457953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 273106 ≠ iter k 2457953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 237: u = 1 + 237*4 = 949, B = 546706, arrivals 59/154. -/
theorem cell1_arrivals :
    iter 59 546706 = 1 ∧ iter 154 4920353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546706 ↔ P 4920353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 546706 ≠ iter k 4920353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 237: u = 7 + 237*8 = 1903, B = 1096210, arrivals 79/98. -/
theorem cell2_arrivals :
    iter 79 1096210 = 1 ∧ iter 98 9865889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096210 ↔ P 9865889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1096210 ≠ iter k 9865889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 237: u = 11 + 237*16 = 3803, B = 2190610, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 2190610 = 1 ∧ iter 118 19715489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2190610 ↔ P 19715489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 185042. -/
theorem cell3_meet : iter 21 2190610 = iter 21 19715489 := by
  decide +kernel
/-- Cell 4 at j = 237: u = 19 + 237*32 = 7603, B = 4379410, arrivals 73/73. -/
theorem cell4_arrivals :
    iter 73 4379410 = 1 ∧ iter 73 39414689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4379410 ↔ P 39414689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 37037. -/
theorem cell4_meet : iter 37 4379410 = iter 37 39414689 := by
  decide +kernel
/-- Cell 5 at j = 237: u = 3 + 237*64 = 15171, B = 8738578, arrivals 196/196. -/
theorem cell5_arrivals :
    iter 196 8738578 = 1 ∧ iter 196 78647201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8738578 ↔ P 78647201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 505622. -/
theorem cell5_meet : iter 58 8738578 = iter 58 78647201 := by
  decide +kernel
/-- Cell 6 at j = 237: u = 99 + 237*128 = 30435, B = 17530642, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 17530642 = 1 ∧ iter 113 157775777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17530642 ↔ P 157775777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 148250. -/
theorem cell6_meet : iter 37 17530642 = iter 37 157775777 := by
  decide +kernel
/-- Cell 7 at j = 237: u = 35 + 237*256 = 60707, B = 34967314, arrivals 141/103. -/
theorem cell7_arrivals :
    iter 141 34967314 = 1 ∧ iter 103 314705825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34967314 ↔ P 314705825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 140, value 2. -/
theorem cell7_meet : iter 140 34967314 = iter 140 314705825 := by
  decide +kernel
/-- Cell 8 at j = 237: u = 419 + 237*512 = 121763, B = 70135570, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 70135570 = 1 ∧ iter 104 631220129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70135570 ↔ P 631220129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 333623. -/
theorem cell8_meet : iter 41 70135570 = iter 41 631220129 := by
  decide +kernel
/-- Cell 9 at j = 237: u = 675 + 237*1024 = 243363, B = 140177170, arrivals 116/135. -/
theorem cell9_arrivals :
    iter 116 140177170 = 1 ∧ iter 135 1261594529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140177170 ↔ P 1261594529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 140177170 ≠ iter k 1261594529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 237: u = 163 + 237*2048 = 485539, B = 279670546, arrivals 71/182. -/
theorem cell10_arrivals :
    iter 71 279670546 = 1 ∧ iter 182 2517034913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279670546 ↔ P 2517034913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 279670546 ≠ iter k 2517034913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 237: u = 1187 + 237*4096 = 971939, B = 559836946, arrivals 99/137. -/
theorem cell11_arrivals :
    iter 99 559836946 = 1 ∧ iter 137 5038532513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559836946 ↔ P 5038532513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 136, value 2. -/
theorem cell11_meet : iter 136 559836946 = iter 136 5038532513 := by
  decide +kernel
/-- Cell 12 at j = 237: u = 7331 + 237*8192 = 1948835, B = 1122529042, arrivals 138/173. -/
theorem cell12_arrivals :
    iter 138 1122529042 = 1 ∧ iter 173 10102761377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122529042 ↔ P 10102761377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1122529042 ≠ iter k 10102761377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 237: u = 3235 + 237*16384 = 3886243, B = 2238476050, arrivals 109/109. -/
theorem cell13_arrivals :
    iter 109 2238476050 = 1 ∧ iter 109 20146284449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2238476050 ↔ P 20146284449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 209. -/
theorem cell13_meet : iter 82 2238476050 = iter 82 20146284449 := by
  decide +kernel
/-- Cell 14 at j = 237: u = 11427 + 237*32768 = 7777443, B = 4479807250, arrivals 124/102. -/
theorem cell14_arrivals :
    iter 124 4479807250 = 1 ∧ iter 102 40318265249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4479807250 ↔ P 40318265249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 2. -/
theorem cell14_meet : iter 123 4479807250 = iter 123 40318265249 := by
  decide +kernel
/-- Cell 16 at j = 237: u = 27811 + 237*131072 = 31091875, B = 17908920082, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 17908920082 = 1 ∧ iter 150 161180280737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17908920082 ↔ P 161180280737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 7478912. -/
theorem cell16_meet : iter 35 17908920082 = iter 35 161180280737 := by
  decide +kernel
/-- Cell 17 at j = 237: u = 224419 + 237*262144 = 62352547, B = 35915067154, arrivals 86/127. -/
theorem cell17_arrivals :
    iter 86 35915067154 = 1 ∧ iter 127 323235604385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35915067154 ↔ P 323235604385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 35915067154 ≠ iter k 323235604385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 237: u = 93347 + 237*524288 = 124349603, B = 71625371410, arrivals 152/198. -/
theorem cell18_arrivals :
    iter 152 71625371410 = 1 ∧ iter 198 644628342689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71625371410 ↔ P 644628342689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 71625371410 = iter 197 644628342689 := by
  decide +kernel
/-- Cell 28 at j = 237: u = 409824419 + 237*452984832 = 107767229603, B = 62073924251410, arrivals 260/149. -/
theorem cell28_arrivals :
    iter 260 62073924251410 = 1 ∧ iter 149 558665318262689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62073924251410 ↔ P 558665318262689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 62073924251410 ≠ iter k 558665318262689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 237: [0, 1, 2, 9, 10, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 273106 ≠ iter k 2457953 ∧
    iter k 546706 ≠ iter k 4920353 ∧
    iter k 1096210 ≠ iter k 9865889 ∧
    iter k 140177170 ≠ iter k 1261594529 ∧
    iter k 279670546 ≠ iter k 2517034913 ∧
    iter k 1122529042 ≠ iter k 10102761377 ∧
    iter k 35915067154 ≠ iter k 323235604385 ∧
    iter k 62073924251410 ≠ iter k 558665318262689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ237
