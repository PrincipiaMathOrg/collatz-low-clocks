set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1095.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1095, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1095 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1095.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1095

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










/-- Cell 0 at j = 1095: u = 0 + 1095*2 = 2190, B = 1261522, arrivals 71/76. -/
theorem cell0_arrivals :
    iter 71 1261522 = 1 ∧ iter 76 11353697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1261522 ↔ P 11353697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1261522 ≠ iter k 11353697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1095: u = 1 + 1095*4 = 4381, B = 2523538, arrivals 50/96. -/
theorem cell1_arrivals :
    iter 50 2523538 = 1 ∧ iter 96 22711841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2523538 ↔ P 22711841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2523538 = iter 95 22711841 := by
  decide +kernel
/-- Cell 2 at j = 1095: u = 7 + 1095*8 = 8767, B = 5049874, arrivals 73/181. -/
theorem cell2_arrivals :
    iter 73 5049874 = 1 ∧ iter 181 45448865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5049874 ↔ P 45448865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 5049874 = iter 180 45448865 := by
  decide +kernel
/-- Cell 3 at j = 1095: u = 11 + 1095*16 = 17531, B = 10097938, arrivals 79/182. -/
theorem cell3_arrivals :
    iter 79 10097938 = 1 ∧ iter 182 90881441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10097938 ↔ P 90881441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10097938 ≠ iter k 90881441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1095: u = 19 + 1095*32 = 35059, B = 20194066, arrivals 164/91. -/
theorem cell4_arrivals :
    iter 164 20194066 = 1 ∧ iter 91 181746593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20194066 ↔ P 181746593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20194066 ≠ iter k 181746593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1095: u = 3 + 1095*64 = 70083, B = 40367890, arrivals 184/157. -/
theorem cell5_arrivals :
    iter 184 40367890 = 1 ∧ iter 157 363311009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40367890 ↔ P 363311009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40367890 ≠ iter k 363311009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1095: u = 99 + 1095*128 = 140259, B = 80789266, arrivals 82/77. -/
theorem cell6_arrivals :
    iter 82 80789266 = 1 ∧ iter 77 727103393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80789266 ↔ P 727103393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 80789266 ≠ iter k 727103393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1095: u = 35 + 1095*256 = 280355, B = 161484562, arrivals 159/224. -/
theorem cell7_arrivals :
    iter 159 161484562 = 1 ∧ iter 224 1453361057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161484562 ↔ P 1453361057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 161484562 ≠ iter k 1453361057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1095: u = 419 + 1095*512 = 561059, B = 323170066, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 323170066 = 1 ∧ iter 141 2908530593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323170066 ↔ P 2908530593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 5758229. -/
theorem cell8_meet : iter 28 323170066 = iter 28 2908530593 := by
  decide +kernel
/-- Cell 9 at j = 1095: u = 675 + 1095*1024 = 1121955, B = 646246162, arrivals 188/96. -/
theorem cell9_arrivals :
    iter 188 646246162 = 1 ∧ iter 96 5816215457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646246162 ↔ P 5816215457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 646246162 = iter 187 5816215457 := by
  decide +kernel
/-- Cell 10 at j = 1095: u = 163 + 1095*2048 = 2242723, B = 1291808530, arrivals 81/165. -/
theorem cell10_arrivals :
    iter 81 1291808530 = 1 ∧ iter 165 11626276769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1291808530 ↔ P 11626276769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 1291808530 = iter 164 11626276769 := by
  decide +kernel
/-- Cell 11 at j = 1095: u = 1187 + 1095*4096 = 4486307, B = 2584112914, arrivals 106/82. -/
theorem cell11_arrivals :
    iter 106 2584112914 = 1 ∧ iter 82 23257016225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2584112914 ↔ P 23257016225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 2. -/
theorem cell11_meet : iter 105 2584112914 = iter 105 23257016225 := by
  decide +kernel
/-- Cell 12 at j = 1095: u = 7331 + 1095*8192 = 8977571, B = 5171080978, arrivals 191/167. -/
theorem cell12_arrivals :
    iter 191 5171080978 = 1 ∧ iter 167 46539728801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5171080978 ↔ P 46539728801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 5171080978 = iter 190 46539728801 := by
  decide +kernel
/-- Cell 13 at j = 1095: u = 3235 + 1095*16384 = 17943715, B = 10335579922, arrivals 303/119. -/
theorem cell13_arrivals :
    iter 303 10335579922 = 1 ∧ iter 119 93020219297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10335579922 ↔ P 93020219297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 302, value 2. -/
theorem cell13_meet : iter 302 10335579922 = iter 302 93020219297 := by
  decide +kernel
/-- Cell 14 at j = 1095: u = 11427 + 1095*32768 = 35892387, B = 20674014994, arrivals 109/185. -/
theorem cell14_arrivals :
    iter 109 20674014994 = 1 ∧ iter 185 186066134945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20674014994 ↔ P 186066134945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 20674014994 = iter 184 186066134945 := by
  decide +kernel
/-- Cell 16 at j = 1095: u = 27811 + 1095*131072 = 143551651, B = 82685751058, arrivals 195/171. -/
theorem cell16_arrivals :
    iter 195 82685751058 = 1 ∧ iter 171 744171759521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82685751058 ↔ P 744171759521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 82685751058 = iter 194 744171759521 := by
  decide +kernel
/-- Cell 17 at j = 1095: u = 224419 + 1095*262144 = 287272099, B = 165468729106, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 165468729106 = 1 ∧ iter 188 1489218561953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165468729106 ↔ P 1489218561953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 335. -/
theorem cell17_meet : iter 143 165468729106 = iter 143 1489218561953 := by
  decide +kernel
/-- Cell 18 at j = 1095: u = 93347 + 1095*524288 = 574188707, B = 330732695314, arrivals 124/197. -/
theorem cell18_arrivals :
    iter 124 330732695314 = 1 ∧ iter 197 2976594257825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330732695314 ↔ P 2976594257825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 330732695314 ≠ iter k 2976594257825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1095: u = 409824419 + 1095*452984832 = 496428215459, B = 285942652104466, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 285942652104466 = 1 ∧ iter 202 2573483868940193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285942652104466 ↔ P 2573483868940193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 2019630449. -/
theorem cell28_meet : iter 71 285942652104466 = iter 71 2573483868940193 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1095: [0, 3, 4, 5, 6, 7, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1261522 ≠ iter k 11353697 ∧
    iter k 10097938 ≠ iter k 90881441 ∧
    iter k 20194066 ≠ iter k 181746593 ∧
    iter k 40367890 ≠ iter k 363311009 ∧
    iter k 80789266 ≠ iter k 727103393 ∧
    iter k 161484562 ≠ iter k 1453361057 ∧
    iter k 330732695314 ≠ iter k 2976594257825 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1095
