set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 945.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 945, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 945 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 945.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ945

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










/-- Cell 0 at j = 945: u = 0 + 945*2 = 1890, B = 1088722, arrivals 144/144. -/
theorem cell0_arrivals :
    iter 144 1088722 = 1 ∧ iter 144 9798497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088722 ↔ P 9798497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 232787. -/
theorem cell0_meet : iter 26 1088722 = iter 26 9798497 := by
  decide +kernel
/-- Cell 1 at j = 945: u = 1 + 945*4 = 3781, B = 2177938, arrivals 64/118. -/
theorem cell1_arrivals :
    iter 64 2177938 = 1 ∧ iter 118 19601441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2177938 ↔ P 19601441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 2177938 = iter 117 19601441 := by
  decide +kernel
/-- Cell 2 at j = 945: u = 7 + 945*8 = 7567, B = 4358674, arrivals 138/146. -/
theorem cell2_arrivals :
    iter 138 4358674 = 1 ∧ iter 146 39228065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4358674 ↔ P 39228065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 4358674 = iter 145 39228065 := by
  decide +kernel
/-- Cell 3 at j = 945: u = 11 + 945*16 = 15131, B = 8715538, arrivals 120/85. -/
theorem cell3_arrivals :
    iter 120 8715538 = 1 ∧ iter 85 78439841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8715538 ↔ P 78439841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8715538 ≠ iter k 78439841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 945: u = 19 + 945*32 = 30259, B = 17429266, arrivals 121/205. -/
theorem cell4_arrivals :
    iter 121 17429266 = 1 ∧ iter 205 156863393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17429266 ↔ P 156863393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 17429266 = iter 204 156863393 := by
  decide +kernel
/-- Cell 5 at j = 945: u = 3 + 945*64 = 60483, B = 34838290, arrivals 84/87. -/
theorem cell5_arrivals :
    iter 84 34838290 = 1 ∧ iter 87 313544609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34838290 ↔ P 313544609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34838290 ≠ iter k 313544609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 945: u = 99 + 945*128 = 121059, B = 69730066, arrivals 69/69. -/
theorem cell6_arrivals :
    iter 69 69730066 = 1 ∧ iter 69 627570593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69730066 ↔ P 627570593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 4417589. -/
theorem cell6_meet : iter 23 69730066 = iter 23 627570593 := by
  decide +kernel
/-- Cell 7 at j = 945: u = 35 + 945*256 = 241955, B = 139366162, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 139366162 = 1 ∧ iter 151 1254295457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139366162 ↔ P 1254295457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 20928530. -/
theorem cell7_meet : iter 17 139366162 = iter 17 1254295457 := by
  decide +kernel
/-- Cell 8 at j = 945: u = 419 + 945*512 = 484259, B = 278933266, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 278933266 = 1 ∧ iter 90 2510399393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278933266 ↔ P 2510399393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 23561570. -/
theorem cell8_meet : iter 21 278933266 = iter 21 2510399393 := by
  decide +kernel
/-- Cell 9 at j = 945: u = 675 + 945*1024 = 968355, B = 557772562, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 557772562 = 1 ∧ iter 153 5019953057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557772562 ↔ P 5019953057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 23557601. -/
theorem cell9_meet : iter 22 557772562 = iter 22 5019953057 := by
  decide +kernel
/-- Cell 10 at j = 945: u = 163 + 945*2048 = 1935523, B = 1114861330, arrivals 127/184. -/
theorem cell10_arrivals :
    iter 127 1114861330 = 1 ∧ iter 184 10033751969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114861330 ↔ P 10033751969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1114861330 ≠ iter k 10033751969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 945: u = 1187 + 945*4096 = 3871907, B = 2230218514, arrivals 193/93. -/
theorem cell11_arrivals :
    iter 193 2230218514 = 1 ∧ iter 93 20071966625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2230218514 ↔ P 20071966625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 2230218514 = iter 192 20071966625 := by
  decide +kernel
/-- Cell 12 at j = 945: u = 7331 + 945*8192 = 7748771, B = 4463292178, arrivals 148/156. -/
theorem cell12_arrivals :
    iter 148 4463292178 = 1 ∧ iter 156 40169629601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4463292178 ↔ P 40169629601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 4463292178 = iter 155 40169629601 := by
  decide +kernel
/-- Cell 13 at j = 945: u = 3235 + 945*16384 = 15486115, B = 8920002322, arrivals 95/157. -/
theorem cell13_arrivals :
    iter 95 8920002322 = 1 ∧ iter 157 80280020897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8920002322 ↔ P 80280020897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 8920002322 = iter 156 80280020897 := by
  decide +kernel
/-- Cell 14 at j = 945: u = 11427 + 945*32768 = 30977187, B = 17842859794, arrivals 188/234. -/
theorem cell14_arrivals :
    iter 188 17842859794 = 1 ∧ iter 234 160585738145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17842859794 ↔ P 160585738145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 17842859794 = iter 233 160585738145 := by
  decide +kernel
/-- Cell 16 at j = 945: u = 27811 + 945*131072 = 123890851, B = 71361130258, arrivals 160/133. -/
theorem cell16_arrivals :
    iter 160 71361130258 = 1 ∧ iter 133 642250172321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71361130258 ↔ P 642250172321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 71361130258 ≠ iter k 642250172321 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 945: u = 224419 + 945*262144 = 247950499, B = 142819487506, arrivals 134/172. -/
theorem cell17_arrivals :
    iter 134 142819487506 = 1 ∧ iter 172 1285375387553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142819487506 ↔ P 1285375387553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 142819487506 = iter 171 1285375387553 := by
  decide +kernel
/-- Cell 18 at j = 945: u = 93347 + 945*524288 = 495545507, B = 285434212114, arrivals 238/284. -/
theorem cell18_arrivals :
    iter 238 285434212114 = 1 ∧ iter 284 2568907909025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285434212114 ↔ P 2568907909025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 283, value 2. -/
theorem cell18_meet : iter 283 285434212114 = iter 283 2568907909025 := by
  decide +kernel
/-- Cell 28 at j = 945: u = 409824419 + 945*452984832 = 428480490659, B = 246804762619666, arrivals 170/167. -/
theorem cell28_arrivals :
    iter 170 246804762619666 = 1 ∧ iter 167 2221242863576993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246804762619666 ↔ P 2221242863576993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 246804762619666 ≠ iter k 2221242863576993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 945: [3, 5, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8715538 ≠ iter k 78439841 ∧
    iter k 34838290 ≠ iter k 313544609 ∧
    iter k 1114861330 ≠ iter k 10033751969 ∧
    iter k 71361130258 ≠ iter k 642250172321 ∧
    iter k 246804762619666 ≠ iter k 2221242863576993 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ945
