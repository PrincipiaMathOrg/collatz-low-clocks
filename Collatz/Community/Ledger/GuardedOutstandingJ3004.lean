set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3004.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3004, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3004 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3004.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3004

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










/-- Cell 0 at j = 3004: u = 0 + 3004*2 = 6008, B = 3460690, arrivals 136/209. -/
theorem cell0_arrivals :
    iter 136 3460690 = 1 ∧ iter 209 31146209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3460690 ↔ P 31146209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3460690 ≠ iter k 31146209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3004: u = 1 + 3004*4 = 12017, B = 6921874, arrivals 107/126. -/
theorem cell1_arrivals :
    iter 107 6921874 = 1 ∧ iter 126 62296865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6921874 ↔ P 62296865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6921874 ≠ iter k 62296865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3004: u = 7 + 3004*8 = 24039, B = 13846546, arrivals 122/138. -/
theorem cell2_arrivals :
    iter 122 13846546 = 1 ∧ iter 138 124618913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13846546 ↔ P 124618913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13846546 = iter 137 124618913 := by
  decide +kernel
/-- Cell 3 at j = 3004: u = 11 + 3004*16 = 48075, B = 27691282, arrivals 139/109. -/
theorem cell3_arrivals :
    iter 139 27691282 = 1 ∧ iter 109 249221537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27691282 ↔ P 249221537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 27691282 = iter 138 249221537 := by
  decide +kernel
/-- Cell 4 at j = 3004: u = 19 + 3004*32 = 96147, B = 55380754, arrivals 140/121. -/
theorem cell4_arrivals :
    iter 140 55380754 = 1 ∧ iter 121 498426785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55380754 ↔ P 498426785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55380754 ≠ iter k 498426785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3004: u = 3 + 3004*64 = 192259, B = 110741266, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 110741266 = 1 ∧ iter 149 996671393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110741266 ↔ P 996671393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 10523639. -/
theorem cell5_meet : iter 24 110741266 = iter 24 996671393 := by
  decide +kernel
/-- Cell 6 at j = 3004: u = 99 + 3004*128 = 384611, B = 221536018, arrivals 210/58. -/
theorem cell6_arrivals :
    iter 210 221536018 = 1 ∧ iter 58 1993824161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221536018 ↔ P 1993824161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 221536018 = iter 209 1993824161 := by
  decide +kernel
/-- Cell 7 at j = 3004: u = 35 + 3004*256 = 769059, B = 442978066, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 442978066 = 1 ∧ iter 143 3986802593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442978066 ↔ P 3986802593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44347826. -/
theorem cell7_meet : iter 16 442978066 = iter 16 3986802593 := by
  decide +kernel
/-- Cell 8 at j = 3004: u = 419 + 3004*512 = 1538467, B = 886157074, arrivals 144/144. -/
theorem cell8_arrivals :
    iter 144 886157074 = 1 ∧ iter 144 7975413665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886157074 ↔ P 7975413665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 31579004. -/
theorem cell8_meet : iter 27 886157074 = iter 27 7975413665 := by
  decide +kernel
/-- Cell 9 at j = 3004: u = 675 + 3004*1024 = 3076771, B = 1772220178, arrivals 77/164. -/
theorem cell9_arrivals :
    iter 77 1772220178 = 1 ∧ iter 164 15949981601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1772220178 ↔ P 15949981601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1772220178 ≠ iter k 15949981601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3004: u = 163 + 3004*2048 = 6152355, B = 3543756562, arrivals 146/130. -/
theorem cell10_arrivals :
    iter 146 3543756562 = 1 ∧ iter 130 31893809057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3543756562 ↔ P 31893809057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3543756562 = iter 145 31893809057 := by
  decide +kernel
/-- Cell 11 at j = 3004: u = 1187 + 3004*4096 = 12305571, B = 7088008978, arrivals 220/90. -/
theorem cell11_arrivals :
    iter 220 7088008978 = 1 ∧ iter 90 63792080801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7088008978 ↔ P 63792080801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 7088008978 = iter 219 63792080801 := by
  decide +kernel
/-- Cell 12 at j = 3004: u = 7331 + 3004*8192 = 24616099, B = 14178873106, arrivals 148/194. -/
theorem cell12_arrivals :
    iter 148 14178873106 = 1 ∧ iter 194 127609857953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14178873106 ↔ P 127609857953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14178873106 = iter 193 127609857953 := by
  decide +kernel
/-- Cell 13 at j = 3004: u = 3235 + 3004*16384 = 49220771, B = 28351164178, arrivals 233/165. -/
theorem cell13_arrivals :
    iter 233 28351164178 = 1 ∧ iter 165 255160477601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28351164178 ↔ P 255160477601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 28351164178 = iter 232 255160477601 := by
  decide +kernel
/-- Cell 14 at j = 3004: u = 11427 + 3004*32768 = 98446499, B = 56705183506, arrivals 150/139. -/
theorem cell14_arrivals :
    iter 150 56705183506 = 1 ∧ iter 139 510346651553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56705183506 ↔ P 510346651553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56705183506 ≠ iter k 510346651553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3004: u = 27811 + 3004*131072 = 393768099, B = 226810425106, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 226810425106 = 1 ∧ iter 171 2041293825953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226810425106 ↔ P 2041293825953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 505162046. -/
theorem cell16_meet : iter 31 226810425106 = iter 31 2041293825953 := by
  decide +kernel
/-- Cell 17 at j = 3004: u = 224419 + 3004*262144 = 787704995, B = 453718077202, arrivals 153/199. -/
theorem cell17_arrivals :
    iter 153 453718077202 = 1 ∧ iter 199 4083462694817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453718077202 ↔ P 4083462694817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 453718077202 = iter 198 4083462694817 := by
  decide +kernel
/-- Cell 18 at j = 3004: u = 93347 + 3004*524288 = 1575054499, B = 907231391506, arrivals 138/162. -/
theorem cell18_arrivals :
    iter 138 907231391506 = 1 ∧ iter 162 8165082523553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907231391506 ↔ P 8165082523553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 907231391506 = iter 161 8165082523553 := by
  decide +kernel
/-- Cell 28 at j = 3004: u = 409824419 + 3004*452984832 = 1361176259747, B = 784037525614354, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 784037525614354 = 1 ∧ iter 243 7056337730529185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784037525614354 ↔ P 7056337730529185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 4672438607. -/
theorem cell28_meet : iter 76 784037525614354 = iter 76 7056337730529185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3004: [0, 1, 4, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3460690 ≠ iter k 31146209 ∧
    iter k 6921874 ≠ iter k 62296865 ∧
    iter k 55380754 ≠ iter k 498426785 ∧
    iter k 1772220178 ≠ iter k 15949981601 ∧
    iter k 56705183506 ≠ iter k 510346651553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3004
