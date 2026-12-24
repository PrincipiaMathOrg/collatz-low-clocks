set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1667.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1667, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1667 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1667.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1667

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










/-- Cell 0 at j = 1667: u = 0 + 1667*2 = 3334, B = 1920466, arrivals 151/83. -/
theorem cell0_arrivals :
    iter 151 1920466 = 1 ∧ iter 83 17284193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1920466 ↔ P 17284193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1920466 = iter 150 17284193 := by
  decide +kernel
/-- Cell 1 at j = 1667: u = 1 + 1667*4 = 6669, B = 3841426, arrivals 52/68. -/
theorem cell1_arrivals :
    iter 52 3841426 = 1 ∧ iter 68 34572833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3841426 ↔ P 34572833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 2. -/
theorem cell1_meet : iter 67 3841426 = iter 67 34572833 := by
  decide +kernel
/-- Cell 2 at j = 1667: u = 7 + 1667*8 = 13343, B = 7685650, arrivals 134/153. -/
theorem cell2_arrivals :
    iter 134 7685650 = 1 ∧ iter 153 69170849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7685650 ↔ P 69170849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7685650 ≠ iter k 69170849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1667: u = 11 + 1667*16 = 26683, B = 15369490, arrivals 154/70. -/
theorem cell3_arrivals :
    iter 154 15369490 = 1 ∧ iter 70 138325409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15369490 ↔ P 138325409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 15369490 = iter 153 138325409 := by
  decide +kernel
/-- Cell 4 at j = 1667: u = 19 + 1667*32 = 53363, B = 30737170, arrivals 71/71. -/
theorem cell4_arrivals :
    iter 71 30737170 = 1 ∧ iter 71 276634529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30737170 ↔ P 276634529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 32492. -/
theorem cell4_meet : iter 40 30737170 = iter 40 276634529 := by
  decide +kernel
/-- Cell 5 at j = 1667: u = 3 + 1667*64 = 106691, B = 61454098, arrivals 156/140. -/
theorem cell5_arrivals :
    iter 156 61454098 = 1 ∧ iter 140 553086881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61454098 ↔ P 553086881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 155, value 2. -/
theorem cell5_meet : iter 155 61454098 = iter 155 553086881 := by
  decide +kernel
/-- Cell 6 at j = 1667: u = 99 + 1667*128 = 213475, B = 122961682, arrivals 157/127. -/
theorem cell6_arrivals :
    iter 157 122961682 = 1 ∧ iter 127 1106655137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122961682 ↔ P 1106655137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 122961682 = iter 156 1106655137 := by
  decide +kernel
/-- Cell 7 at j = 1667: u = 35 + 1667*256 = 426787, B = 245829394, arrivals 74/158. -/
theorem cell7_arrivals :
    iter 74 245829394 = 1 ∧ iter 158 2212464545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245829394 ↔ P 2212464545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 157, value 2. -/
theorem cell7_meet : iter 157 245829394 = iter 157 2212464545 := by
  decide +kernel
/-- Cell 8 at j = 1667: u = 419 + 1667*512 = 853923, B = 491859730, arrivals 159/159. -/
theorem cell8_arrivals :
    iter 159 491859730 = 1 ∧ iter 159 4426737569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491859730 ↔ P 4426737569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 911. -/
theorem cell8_meet : iter 130 491859730 = iter 130 4426737569 := by
  decide +kernel
/-- Cell 9 at j = 1667: u = 675 + 1667*1024 = 1707683, B = 983625490, arrivals 76/168. -/
theorem cell9_arrivals :
    iter 76 983625490 = 1 ∧ iter 168 8852629409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983625490 ↔ P 8852629409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 983625490 = iter 167 8852629409 := by
  decide +kernel
/-- Cell 10 at j = 1667: u = 163 + 1667*2048 = 3414179, B = 1966567186, arrivals 142/77. -/
theorem cell10_arrivals :
    iter 142 1966567186 = 1 ∧ iter 77 17699104673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1966567186 ↔ P 17699104673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1966567186 ≠ iter k 17699104673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1667: u = 1187 + 1667*4096 = 6829219, B = 3933630226, arrivals 162/132. -/
theorem cell11_arrivals :
    iter 162 3933630226 = 1 ∧ iter 132 35402672033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3933630226 ↔ P 35402672033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 161, value 2. -/
theorem cell11_meet : iter 161 3933630226 = iter 161 35402672033 := by
  decide +kernel
/-- Cell 12 at j = 1667: u = 7331 + 1667*8192 = 13663395, B = 7870115602, arrivals 144/147. -/
theorem cell12_arrivals :
    iter 144 7870115602 = 1 ∧ iter 147 70831040417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7870115602 ↔ P 70831040417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7870115602 ≠ iter k 70831040417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1667: u = 3235 + 1667*16384 = 27315363, B = 15733649170, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 15733649170 = 1 ∧ iter 164 141602842529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15733649170 ↔ P 141602842529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 99789473. -/
theorem cell13_meet : iter 39 15733649170 = iter 39 141602842529 := by
  decide +kernel
/-- Cell 14 at j = 1667: u = 11427 + 1667*32768 = 54635683, B = 31470153490, arrivals 149/165. -/
theorem cell14_arrivals :
    iter 149 31470153490 = 1 ∧ iter 165 283231381409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31470153490 ↔ P 283231381409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 31470153490 = iter 164 283231381409 := by
  decide +kernel
/-- Cell 16 at j = 1667: u = 27811 + 1667*131072 = 218524835, B = 125870305042, arrivals 167/156. -/
theorem cell16_arrivals :
    iter 167 125870305042 = 1 ∧ iter 156 1132832745377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125870305042 ↔ P 1132832745377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 125870305042 ≠ iter k 1132832745377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1667: u = 224419 + 1667*262144 = 437218467, B = 251837837074, arrivals 141/306. -/
theorem cell17_arrivals :
    iter 141 251837837074 = 1 ∧ iter 306 2266540533665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251837837074 ↔ P 2266540533665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 251837837074 ≠ iter k 2266540533665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1667: u = 93347 + 1667*524288 = 874081443, B = 503470911250, arrivals 169/169. -/
theorem cell18_arrivals :
    iter 169 503470911250 = 1 ∧ iter 169 4531238201249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503470911250 ↔ P 4531238201249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 1873145. -/
theorem cell18_meet : iter 64 503470911250 = iter 64 4531238201249 := by
  decide +kernel
/-- Cell 28 at j = 1667: u = 409824419 + 1667*452984832 = 755535539363, B = 435188470673170, arrivals 266/274. -/
theorem cell28_arrivals :
    iter 266 435188470673170 = 1 ∧ iter 274 3916696236058529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435188470673170 ↔ P 3916696236058529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 273, value 2. -/
theorem cell28_meet : iter 273 435188470673170 = iter 273 3916696236058529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1667: [2, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7685650 ≠ iter k 69170849 ∧
    iter k 1966567186 ≠ iter k 17699104673 ∧
    iter k 7870115602 ≠ iter k 70831040417 ∧
    iter k 125870305042 ≠ iter k 1132832745377 ∧
    iter k 251837837074 ≠ iter k 2266540533665 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1667
