set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 707.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 707, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 707 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 707.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ707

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










/-- Cell 0 at j = 707: u = 0 + 707*2 = 1414, B = 814546, arrivals 69/115. -/
theorem cell0_arrivals :
    iter 69 814546 = 1 ∧ iter 115 7330913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814546 ↔ P 7330913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 814546 = iter 114 7330913 := by
  decide +kernel
/-- Cell 1 at j = 707: u = 1 + 707*4 = 2829, B = 1629586, arrivals 78/116. -/
theorem cell1_arrivals :
    iter 78 1629586 = 1 ∧ iter 116 14666273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1629586 ↔ P 14666273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 1629586 = iter 115 14666273 := by
  decide +kernel
/-- Cell 2 at j = 707: u = 7 + 707*8 = 5663, B = 3261970, arrivals 136/136. -/
theorem cell2_arrivals :
    iter 136 3261970 = 1 ∧ iter 136 29357729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3261970 ↔ P 29357729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 389. -/
theorem cell2_meet : iter 59 3261970 = iter 59 29357729 := by
  decide +kernel
/-- Cell 3 at j = 707: u = 11 + 707*16 = 11323, B = 6522130, arrivals 80/156. -/
theorem cell3_arrivals :
    iter 80 6522130 = 1 ∧ iter 156 58699169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6522130 ↔ P 58699169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 6522130 = iter 155 58699169 := by
  decide +kernel
/-- Cell 4 at j = 707: u = 19 + 707*32 = 22643, B = 13042450, arrivals 157/119. -/
theorem cell4_arrivals :
    iter 157 13042450 = 1 ∧ iter 119 117382049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13042450 ↔ P 117382049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 13042450 = iter 156 117382049 := by
  decide +kernel
/-- Cell 5 at j = 707: u = 3 + 707*64 = 45251, B = 26064658, arrivals 82/158. -/
theorem cell5_arrivals :
    iter 82 26064658 = 1 ∧ iter 158 234581921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26064658 ↔ P 234581921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 26064658 = iter 157 234581921 := by
  decide +kernel
/-- Cell 6 at j = 707: u = 99 + 707*128 = 90595, B = 52182802, arrivals 121/51. -/
theorem cell6_arrivals :
    iter 121 52182802 = 1 ∧ iter 51 469645217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52182802 ↔ P 469645217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 52182802 = iter 120 469645217 := by
  decide +kernel
/-- Cell 7 at j = 707: u = 35 + 707*256 = 181027, B = 104271634, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 104271634 = 1 ∧ iter 122 938444705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104271634 ↔ P 938444705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 86, value 443. -/
theorem cell7_meet : iter 86 104271634 = iter 86 938444705 := by
  decide +kernel
/-- Cell 8 at j = 707: u = 419 + 707*512 = 362403, B = 208744210, arrivals 142/123. -/
theorem cell8_arrivals :
    iter 142 208744210 = 1 ∧ iter 123 1878697889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208744210 ↔ P 1878697889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 208744210 ≠ iter k 1878697889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 707: u = 675 + 707*1024 = 724643, B = 417394450, arrivals 143/78. -/
theorem cell9_arrivals :
    iter 143 417394450 = 1 ∧ iter 78 3756550049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417394450 ↔ P 3756550049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 417394450 ≠ iter k 3756550049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 707: u = 163 + 707*2048 = 1448099, B = 834105106, arrivals 247/109. -/
theorem cell10_arrivals :
    iter 247 834105106 = 1 ∧ iter 109 7506945953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834105106 ↔ P 7506945953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 246, value 2. -/
theorem cell10_meet : iter 246 834105106 = iter 246 7506945953 := by
  decide +kernel
/-- Cell 11 at j = 707: u = 1187 + 707*4096 = 2897059, B = 1668706066, arrivals 164/156. -/
theorem cell11_arrivals :
    iter 164 1668706066 = 1 ∧ iter 156 15018354593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1668706066 ↔ P 15018354593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 1668706066 = iter 163 15018354593 := by
  decide +kernel
/-- Cell 12 at j = 707: u = 7331 + 707*8192 = 5799075, B = 3340267282, arrivals 108/127. -/
theorem cell12_arrivals :
    iter 108 3340267282 = 1 ∧ iter 127 30062405537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3340267282 ↔ P 30062405537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3340267282 ≠ iter k 30062405537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 707: u = 3235 + 707*16384 = 11586723, B = 6673952530, arrivals 250/185. -/
theorem cell13_arrivals :
    iter 250 6673952530 = 1 ∧ iter 185 60065572769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6673952530 ↔ P 60065572769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6673952530 ≠ iter k 60065572769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 707: u = 11427 + 707*32768 = 23178403, B = 13350760210, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 13350760210 = 1 ∧ iter 129 120156841889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13350760210 ↔ P 120156841889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 38. -/
theorem cell14_meet : iter 114 13350760210 = iter 114 120156841889 := by
  decide +kernel
/-- Cell 16 at j = 707: u = 27811 + 707*131072 = 92695715, B = 53392731922, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 53392731922 = 1 ∧ iter 169 480534587297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53392731922 ↔ P 480534587297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 22297241. -/
theorem cell16_meet : iter 35 53392731922 = iter 35 480534587297 := by
  decide +kernel
/-- Cell 17 at j = 707: u = 224419 + 707*262144 = 185560227, B = 106882690834, arrivals 132/132. -/
theorem cell17_arrivals :
    iter 132 106882690834 = 1 ∧ iter 132 961944217505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106882690834 ↔ P 961944217505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 22394. -/
theorem cell17_meet : iter 84 106882690834 = iter 84 961944217505 := by
  decide +kernel
/-- Cell 18 at j = 707: u = 93347 + 707*524288 = 370764963, B = 213560618770, arrivals 163/147. -/
theorem cell18_arrivals :
    iter 163 213560618770 = 1 ∧ iter 147 1922045568929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213560618770 ↔ P 1922045568929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 213560618770 = iter 162 1922045568929 := by
  decide +kernel
/-- Cell 28 at j = 707: u = 409824419 + 707*452984832 = 320670100643, B = 184705977970450, arrivals 249/214. -/
theorem cell28_arrivals :
    iter 249 184705977970450 = 1 ∧ iter 214 1662353801734049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184705977970450 ↔ P 1662353801734049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 184705977970450 ≠ iter k 1662353801734049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 707: [8, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 208744210 ≠ iter k 1878697889 ∧
    iter k 417394450 ≠ iter k 3756550049 ∧
    iter k 3340267282 ≠ iter k 30062405537 ∧
    iter k 6673952530 ≠ iter k 60065572769 ∧
    iter k 184705977970450 ≠ iter k 1662353801734049 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ707
