set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 441.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 441, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 441 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 441.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ441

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










/-- Cell 0 at j = 441: u = 0 + 441*2 = 882, B = 508114, arrivals 57/119. -/
theorem cell0_arrivals :
    iter 57 508114 = 1 ∧ iter 119 4573025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508114 ↔ P 4573025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 508114 = iter 118 4573025 := by
  decide +kernel
/-- Cell 1 at j = 441: u = 1 + 441*4 = 1765, B = 1016722, arrivals 82/139. -/
theorem cell1_arrivals :
    iter 82 1016722 = 1 ∧ iter 139 9150497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016722 ↔ P 9150497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1016722 ≠ iter k 9150497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 441: u = 7 + 441*8 = 3535, B = 2036242, arrivals 45/129. -/
theorem cell2_arrivals :
    iter 45 2036242 = 1 ∧ iter 129 18326177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2036242 ↔ P 18326177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 2036242 = iter 128 18326177 := by
  decide +kernel
/-- Cell 3 at j = 441: u = 11 + 441*16 = 7067, B = 4070674, arrivals 111/76. -/
theorem cell3_arrivals :
    iter 111 4070674 = 1 ∧ iter 76 36636065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4070674 ↔ P 36636065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4070674 ≠ iter k 36636065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 441: u = 19 + 441*32 = 14131, B = 8139538, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 8139538 = 1 ∧ iter 150 73255841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8139538 ↔ P 73255841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 73505. -/
theorem cell4_meet : iter 48 8139538 = iter 48 73255841 := by
  decide +kernel
/-- Cell 5 at j = 441: u = 3 + 441*64 = 28227, B = 16258834, arrivals 151/62. -/
theorem cell5_arrivals :
    iter 151 16258834 = 1 ∧ iter 62 146329505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16258834 ↔ P 146329505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16258834 ≠ iter k 146329505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 441: u = 99 + 441*128 = 56547, B = 32571154, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 32571154 = 1 ∧ iter 133 293140385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32571154 ↔ P 293140385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 3668393. -/
theorem cell6_meet : iter 19 32571154 = iter 19 293140385 := by
  decide +kernel
/-- Cell 7 at j = 441: u = 35 + 441*256 = 112931, B = 65048338, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 65048338 = 1 ∧ iter 134 585435041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65048338 ↔ P 585435041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 9768269. -/
theorem cell7_meet : iter 17 65048338 = iter 17 585435041 := by
  decide +kernel
/-- Cell 8 at j = 441: u = 419 + 441*512 = 226211, B = 130297618, arrivals 146/154. -/
theorem cell8_arrivals :
    iter 146 130297618 = 1 ∧ iter 154 1172678561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130297618 ↔ P 1172678561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 130297618 = iter 153 1172678561 := by
  decide +kernel
/-- Cell 9 at j = 441: u = 675 + 441*1024 = 452259, B = 260501266, arrivals 136/98. -/
theorem cell9_arrivals :
    iter 136 260501266 = 1 ∧ iter 98 2344511393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260501266 ↔ P 2344511393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 260501266 = iter 135 2344511393 := by
  decide +kernel
/-- Cell 10 at j = 441: u = 163 + 441*2048 = 903331, B = 520318738, arrivals 67/137. -/
theorem cell10_arrivals :
    iter 67 520318738 = 1 ∧ iter 137 4682868641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520318738 ↔ P 4682868641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 520318738 = iter 136 4682868641 := by
  decide +kernel
/-- Cell 11 at j = 441: u = 1187 + 441*4096 = 1807523, B = 1041133330, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 1041133330 = 1 ∧ iter 138 9370199969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041133330 ↔ P 9370199969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 123, value 38. -/
theorem cell11_meet : iter 123 1041133330 = iter 123 9370199969 := by
  decide +kernel
/-- Cell 12 at j = 441: u = 7331 + 441*8192 = 3620003, B = 2085121810, arrivals 101/261. -/
theorem cell12_arrivals :
    iter 101 2085121810 = 1 ∧ iter 261 18766096289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2085121810 ↔ P 18766096289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 260, value 2. -/
theorem cell12_meet : iter 260 2085121810 = iter 260 18766096289 := by
  decide +kernel
/-- Cell 13 at j = 441: u = 3235 + 441*16384 = 7228579, B = 4163661586, arrivals 140/224. -/
theorem cell13_arrivals :
    iter 140 4163661586 = 1 ∧ iter 224 37472954273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4163661586 ↔ P 37472954273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 4163661586 = iter 223 37472954273 := by
  decide +kernel
/-- Cell 14 at j = 441: u = 11427 + 441*32768 = 14462115, B = 8330178322, arrivals 160/244. -/
theorem cell14_arrivals :
    iter 160 8330178322 = 1 ∧ iter 244 74971604897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8330178322 ↔ P 74971604897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 8330178322 = iter 243 74971604897 := by
  decide +kernel
/-- Cell 16 at j = 441: u = 27811 + 441*131072 = 57830563, B = 33310404370, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 33310404370 = 1 ∧ iter 189 299793639329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33310404370 ↔ P 299793639329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 281691614. -/
theorem cell16_meet : iter 37 33310404370 = iter 37 299793639329 := by
  decide +kernel
/-- Cell 17 at j = 441: u = 224419 + 441*262144 = 115829923, B = 66718035730, arrivals 190/255. -/
theorem cell17_arrivals :
    iter 190 66718035730 = 1 ∧ iter 255 600462321569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66718035730 ↔ P 600462321569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 66718035730 ≠ iter k 600462321569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 441: u = 93347 + 441*524288 = 231304355, B = 133231308562, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 133231308562 = 1 ∧ iter 145 1199081777057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133231308562 ↔ P 1199081777057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 38. -/
theorem cell18_meet : iter 130 133231308562 = iter 130 1199081777057 := by
  decide +kernel
/-- Cell 28 at j = 441: u = 409824419 + 441*452984832 = 200176135331, B = 115301453950738, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 115301453950738 = 1 ∧ iter 207 1037713085556641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115301453950738 ↔ P 1037713085556641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 11310851. -/
theorem cell28_meet : iter 74 115301453950738 = iter 74 1037713085556641 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 441: [1, 3, 5, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1016722 ≠ iter k 9150497 ∧
    iter k 4070674 ≠ iter k 36636065 ∧
    iter k 16258834 ≠ iter k 146329505 ∧
    iter k 66718035730 ≠ iter k 600462321569 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ441
