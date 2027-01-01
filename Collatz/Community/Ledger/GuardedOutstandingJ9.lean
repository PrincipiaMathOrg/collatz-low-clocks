set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 9.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 9, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 9 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 9.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ9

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




/-- Cell 0 at j = 9: u = 0 + 9*2 = 18, B = 10450, arrivals 58/88. -/
theorem cell0_arrivals :
    iter 58 10450 = 1 ∧ iter 88 94049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10450 ↔ P 94049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 2. -/
theorem cell0_meet : iter 87 10450 = iter 87 94049 := by
  decide +kernel
/-- Cell 1 at j = 9: u = 1 + 9*4 = 37, B = 21394, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 21394 = 1 ∧ iter 124 192545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21394 ↔ P 192545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 47. -/
theorem cell1_meet : iter 58 21394 = iter 58 192545 := by
  decide +kernel
/-- Cell 2 at j = 9: u = 7 + 9*8 = 79, B = 45586, arrivals 87/114. -/
theorem cell2_arrivals :
    iter 87 45586 = 1 ∧ iter 114 410273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45586 ↔ P 410273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 45586 ≠ iter k 410273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 9: u = 11 + 9*16 = 155, B = 89362, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 89362 = 1 ∧ iter 96 804257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89362 ↔ P 804257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 16985. -/
theorem cell3_meet : iter 23 89362 = iter 23 804257 := by
  decide +kernel
/-- Cell 4 at j = 9: u = 19 + 9*32 = 307, B = 176914, arrivals 70/70. -/
theorem cell4_arrivals :
    iter 70 176914 = 1 ∧ iter 70 1592225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176914 ↔ P 1592225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 13466. -/
theorem cell4_meet : iter 37 176914 = iter 37 1592225 := by
  decide +kernel
/-- Cell 5 at j = 9: u = 3 + 9*64 = 579, B = 333586, arrivals 66/66. -/
theorem cell5_arrivals :
    iter 66 333586 = 1 ∧ iter 66 3002273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333586 ↔ P 3002273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 56357. -/
theorem cell5_meet : iter 20 333586 = iter 20 3002273 := by
  decide +kernel
/-- Cell 6 at j = 9: u = 99 + 9*128 = 1251, B = 720658, arrivals 80/132. -/
theorem cell6_arrivals :
    iter 80 720658 = 1 ∧ iter 132 6485921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720658 ↔ P 6485921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 720658 = iter 131 6485921 := by
  decide +kernel
/-- Cell 7 at j = 9: u = 35 + 9*256 = 2339, B = 1347346, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 1347346 = 1 ∧ iter 122 12126113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1347346 ↔ P 12126113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 202331. -/
theorem cell7_meet : iter 17 1347346 = iter 17 12126113 := by
  decide +kernel
/-- Cell 8 at j = 9: u = 419 + 9*512 = 5027, B = 2895634, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 2895634 = 1 ∧ iter 150 26060705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2895634 ↔ P 26060705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 163064. -/
theorem cell8_meet : iter 20 2895634 = iter 20 26060705 := by
  decide +kernel
/-- Cell 9 at j = 9: u = 675 + 9*1024 = 9891, B = 5697298, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 5697298 = 1 ∧ iter 197 51275681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5697298 ↔ P 51275681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 160418. -/
theorem cell9_meet : iter 21 5697298 = iter 21 51275681 := by
  decide +kernel
/-- Cell 10 at j = 9: u = 163 + 9*2048 = 18595, B = 10710802, arrivals 152/114. -/
theorem cell10_arrivals :
    iter 152 10710802 = 1 ∧ iter 114 96397217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10710802 ↔ P 96397217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 10710802 = iter 151 96397217 := by
  decide +kernel
/-- Cell 11 at j = 9: u = 1187 + 9*4096 = 38051, B = 21917458, arrivals 161/115. -/
theorem cell11_arrivals :
    iter 161 21917458 = 1 ∧ iter 115 197257121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21917458 ↔ P 197257121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 21917458 = iter 160 197257121 := by
  decide +kernel
/-- Cell 12 at j = 9: u = 7331 + 9*8192 = 81059, B = 46690066, arrivals 124/143. -/
theorem cell12_arrivals :
    iter 124 46690066 = 1 ∧ iter 143 420210593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46690066 ↔ P 420210593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 46690066 ≠ iter k 420210593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 9: u = 3235 + 9*16384 = 150691, B = 86798098, arrivals 98/174. -/
theorem cell13_arrivals :
    iter 98 86798098 = 1 ∧ iter 174 781182881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86798098 ↔ P 781182881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 86798098 = iter 173 781182881 := by
  decide +kernel
/-- Cell 14 at j = 9: u = 11427 + 9*32768 = 306339, B = 176451346, arrivals 175/156. -/
theorem cell14_arrivals :
    iter 175 176451346 = 1 ∧ iter 156 1588062113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176451346 ↔ P 1588062113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 176451346 ≠ iter k 1588062113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 9: u = 27811 + 9*131072 = 1207459, B = 695496466, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 695496466 = 1 ∧ iter 158 6259468193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695496466 ↔ P 6259468193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 5528. -/
theorem cell16_meet : iter 74 695496466 = iter 74 6259468193 := by
  decide +kernel
/-- Cell 17 at j = 9: u = 224419 + 9*262144 = 2583715, B = 1488219922, arrivals 110/110. -/
theorem cell17_arrivals :
    iter 110 1488219922 = 1 ∧ iter 110 13393979297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1488219922 ↔ P 13393979297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 100, value 11. -/
theorem cell17_meet : iter 100 1488219922 = iter 100 13393979297 := by
  decide +kernel
/-- Cell 18 at j = 9: u = 93347 + 9*524288 = 4811939, B = 2771676946, arrivals 122/160. -/
theorem cell18_arrivals :
    iter 122 2771676946 = 1 ∧ iter 160 24945092513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2771676946 ↔ P 24945092513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 2. -/
theorem cell18_meet : iter 159 2771676946 = iter 159 24945092513 := by
  decide +kernel
/-- Cell 28 at j = 9: u = 409824419 + 9*452984832 = 4486687907, B = 2584332234514, arrivals 184/146. -/
theorem cell28_arrivals :
    iter 184 2584332234514 = 1 ∧ iter 146 23258990110625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2584332234514 ↔ P 23258990110625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 183, value 2. -/
theorem cell28_meet : iter 183 2584332234514 = iter 183 23258990110625 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 9: [2, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 45586 ≠ iter k 410273 ∧
    iter k 46690066 ≠ iter k 420210593 ∧
    iter k 176451346 ≠ iter k 1588062113 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ9
