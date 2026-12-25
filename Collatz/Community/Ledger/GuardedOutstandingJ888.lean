set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 888.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 888, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 888 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 888.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ888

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










/-- Cell 0 at j = 888: u = 0 + 888*2 = 1776, B = 1023058, arrivals 71/101. -/
theorem cell0_arrivals :
    iter 71 1023058 = 1 ∧ iter 101 9207521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023058 ↔ P 9207521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1023058 = iter 100 9207521 := by
  decide +kernel
/-- Cell 1 at j = 888: u = 1 + 888*4 = 3553, B = 2046610, arrivals 148/102. -/
theorem cell1_arrivals :
    iter 148 2046610 = 1 ∧ iter 102 18419489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2046610 ↔ P 18419489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 2046610 = iter 147 18419489 := by
  decide +kernel
/-- Cell 2 at j = 888: u = 7 + 888*8 = 7111, B = 4096018, arrivals 130/168. -/
theorem cell2_arrivals :
    iter 130 4096018 = 1 ∧ iter 168 36864161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4096018 ↔ P 36864161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 4096018 = iter 167 36864161 := by
  decide +kernel
/-- Cell 3 at j = 888: u = 11 + 888*16 = 14219, B = 8190226, arrivals 158/150. -/
theorem cell3_arrivals :
    iter 158 8190226 = 1 ∧ iter 150 73712033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8190226 ↔ P 73712033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 8190226 = iter 157 73712033 := by
  decide +kernel
/-- Cell 4 at j = 888: u = 19 + 888*32 = 28435, B = 16378642, arrivals 178/105. -/
theorem cell4_arrivals :
    iter 178 16378642 = 1 ∧ iter 105 147407777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16378642 ↔ P 147407777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16378642 ≠ iter k 147407777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 888: u = 3 + 888*64 = 56835, B = 32737042, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 32737042 = 1 ∧ iter 152 294633377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32737042 ↔ P 294633377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 76, value 587. -/
theorem cell5_meet : iter 76 32737042 = iter 76 294633377 := by
  decide +kernel
/-- Cell 6 at j = 888: u = 99 + 888*128 = 113763, B = 65527570, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 65527570 = 1 ∧ iter 161 589748129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65527570 ↔ P 589748129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 821738. -/
theorem cell6_meet : iter 103 65527570 = iter 103 589748129 := by
  decide +kernel
/-- Cell 7 at j = 888: u = 35 + 888*256 = 227363, B = 130961170, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 130961170 = 1 ∧ iter 81 1178650529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130961170 ↔ P 1178650529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13110905. -/
theorem cell7_meet : iter 16 130961170 = iter 16 1178650529 := by
  decide +kernel
/-- Cell 8 at j = 888: u = 419 + 888*512 = 455075, B = 262123282, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 262123282 = 1 ∧ iter 174 2359109537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262123282 ↔ P 2359109537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 19681445. -/
theorem cell8_meet : iter 18 262123282 = iter 18 2359109537 := by
  decide +kernel
/-- Cell 9 at j = 888: u = 675 + 888*1024 = 909987, B = 524152594, arrivals 156/83. -/
theorem cell9_arrivals :
    iter 156 524152594 = 1 ∧ iter 83 4717373345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524152594 ↔ P 4717373345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 524152594 ≠ iter k 4717373345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 888: u = 163 + 888*2048 = 1818787, B = 1047621394, arrivals 81/133. -/
theorem cell10_arrivals :
    iter 81 1047621394 = 1 ∧ iter 133 9428592545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047621394 ↔ P 9428592545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 1047621394 = iter 132 9428592545 := by
  decide +kernel
/-- Cell 11 at j = 888: u = 1187 + 888*4096 = 3638435, B = 2095738642, arrivals 234/85. -/
theorem cell11_arrivals :
    iter 234 2095738642 = 1 ∧ iter 85 18861647777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2095738642 ↔ P 18861647777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2095738642 ≠ iter k 18861647777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 888: u = 7331 + 888*8192 = 7281827, B = 4194332434, arrivals 178/178. -/
theorem cell12_arrivals :
    iter 178 4194332434 = 1 ∧ iter 178 37748991905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4194332434 ↔ P 37748991905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 85, value 11864. -/
theorem cell12_meet : iter 85 4194332434 = iter 85 37748991905 := by
  decide +kernel
/-- Cell 13 at j = 888: u = 3235 + 888*16384 = 14552227, B = 8382082834, arrivals 122/220. -/
theorem cell13_arrivals :
    iter 122 8382082834 = 1 ∧ iter 220 75438745505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8382082834 ↔ P 75438745505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 8382082834 = iter 219 75438745505 := by
  decide +kernel
/-- Cell 14 at j = 888: u = 11427 + 888*32768 = 29109411, B = 16767020818, arrivals 153/161. -/
theorem cell14_arrivals :
    iter 153 16767020818 = 1 ∧ iter 161 150903187361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16767020818 ↔ P 150903187361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 16767020818 = iter 160 150903187361 := by
  decide +kernel
/-- Cell 16 at j = 888: u = 27811 + 888*131072 = 116419747, B = 67057774354, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 67057774354 = 1 ∧ iter 125 603519969185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67057774354 ↔ P 603519969185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 19936352. -/
theorem cell16_meet : iter 45 67057774354 = iter 45 603519969185 := by
  decide +kernel
/-- Cell 17 at j = 888: u = 224419 + 888*262144 = 233008291, B = 134212775698, arrivals 91/213. -/
theorem cell17_arrivals :
    iter 91 134212775698 = 1 ∧ iter 213 1207914981281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134212775698 ↔ P 1207914981281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 134212775698 = iter 212 1207914981281 := by
  decide +kernel
/-- Cell 18 at j = 888: u = 93347 + 888*524288 = 465661091, B = 268220788498, arrivals 165/146. -/
theorem cell18_arrivals :
    iter 165 268220788498 = 1 ∧ iter 146 2413987096481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268220788498 ↔ P 2413987096481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 268220788498 ≠ iter k 2413987096481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 888: u = 409824419 + 888*452984832 = 402660355235, B = 231932364615442, arrivals 146/189. -/
theorem cell28_arrivals :
    iter 146 231932364615442 = 1 ∧ iter 189 2087391281538977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231932364615442 ↔ P 2087391281538977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 231932364615442 ≠ iter k 2087391281538977 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 888: [4, 9, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16378642 ≠ iter k 147407777 ∧
    iter k 524152594 ≠ iter k 4717373345 ∧
    iter k 2095738642 ≠ iter k 18861647777 ∧
    iter k 268220788498 ≠ iter k 2413987096481 ∧
    iter k 231932364615442 ≠ iter k 2087391281538977 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ888
