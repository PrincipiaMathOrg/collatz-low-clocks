set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2880.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2880, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2880 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2880.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2880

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










/-- Cell 0 at j = 2880: u = 0 + 2880*2 = 5760, B = 3317842, arrivals 155/155. -/
theorem cell0_arrivals :
    iter 155 3317842 = 1 ∧ iter 155 29860577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3317842 ↔ P 29860577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 505037. -/
theorem cell0_meet : iter 36 3317842 = iter 36 29860577 := by
  decide +kernel
/-- Cell 1 at j = 2880: u = 1 + 2880*4 = 11521, B = 6636178, arrivals 91/183. -/
theorem cell1_arrivals :
    iter 91 6636178 = 1 ∧ iter 183 59725601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6636178 ↔ P 59725601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 6636178 = iter 182 59725601 := by
  decide +kernel
/-- Cell 2 at j = 2880: u = 7 + 2880*8 = 23047, B = 13275154, arrivals 95/100. -/
theorem cell2_arrivals :
    iter 95 13275154 = 1 ∧ iter 100 119476385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13275154 ↔ P 119476385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13275154 ≠ iter k 119476385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2880: u = 11 + 2880*16 = 46091, B = 26548498, arrivals 158/250. -/
theorem cell3_arrivals :
    iter 158 26548498 = 1 ∧ iter 250 238936481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26548498 ↔ P 238936481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 249, value 2. -/
theorem cell3_meet : iter 249 26548498 = iter 249 238936481 := by
  decide +kernel
/-- Cell 4 at j = 2880: u = 19 + 2880*32 = 92179, B = 53095186, arrivals 159/129. -/
theorem cell4_arrivals :
    iter 159 53095186 = 1 ∧ iter 129 477856673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53095186 ↔ P 477856673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 53095186 = iter 158 477856673 := by
  decide +kernel
/-- Cell 5 at j = 2880: u = 3 + 2880*64 = 184323, B = 106170130, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 106170130 = 1 ∧ iter 160 955531169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106170130 ↔ P 955531169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 11957627. -/
theorem cell5_meet : iter 19 106170130 = iter 19 955531169 := by
  decide +kernel
/-- Cell 6 at j = 2880: u = 99 + 2880*128 = 368739, B = 212393746, arrivals 134/207. -/
theorem cell6_arrivals :
    iter 134 212393746 = 1 ∧ iter 207 1911543713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212393746 ↔ P 1911543713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 212393746 ≠ iter k 1911543713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2880: u = 35 + 2880*256 = 737315, B = 424693522, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 424693522 = 1 ∧ iter 162 3822241697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424693522 ↔ P 3822241697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42517307. -/
theorem cell7_meet : iter 16 424693522 = iter 16 3822241697 := by
  decide +kernel
/-- Cell 8 at j = 2880: u = 419 + 2880*512 = 1474979, B = 849587986, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 849587986 = 1 ∧ iter 133 7646291873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849587986 ↔ P 7646291873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 63791048. -/
theorem cell8_meet : iter 18 849587986 = iter 18 7646291873 := by
  decide +kernel
/-- Cell 9 at j = 2880: u = 675 + 2880*1024 = 2949795, B = 1699082002, arrivals 164/186. -/
theorem cell9_arrivals :
    iter 164 1699082002 = 1 ∧ iter 186 15291738017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1699082002 ↔ P 15291738017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1699082002 = iter 185 15291738017 := by
  decide +kernel
/-- Cell 10 at j = 2880: u = 163 + 2880*2048 = 5898403, B = 3397480210, arrivals 138/230. -/
theorem cell10_arrivals :
    iter 138 3397480210 = 1 ∧ iter 230 30577321889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3397480210 ↔ P 30577321889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 3397480210 = iter 229 30577321889 := by
  decide +kernel
/-- Cell 11 at j = 2880: u = 1187 + 2880*4096 = 11797667, B = 6795456274, arrivals 188/136. -/
theorem cell11_arrivals :
    iter 188 6795456274 = 1 ∧ iter 136 61159106465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6795456274 ↔ P 61159106465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 6795456274 = iter 187 61159106465 := by
  decide +kernel
/-- Cell 12 at j = 2880: u = 7331 + 2880*8192 = 23600291, B = 13593767698, arrivals 167/105. -/
theorem cell12_arrivals :
    iter 167 13593767698 = 1 ∧ iter 105 122343909281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13593767698 ↔ P 122343909281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 13593767698 = iter 166 122343909281 := by
  decide +kernel
/-- Cell 13 at j = 2880: u = 3235 + 2880*16384 = 47189155, B = 27180953362, arrivals 141/138. -/
theorem cell13_arrivals :
    iter 141 27180953362 = 1 ∧ iter 138 244628580257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27180953362 ↔ P 244628580257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27180953362 ≠ iter k 244628580257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2880: u = 11427 + 2880*32768 = 94383267, B = 54364761874, arrivals 139/169. -/
theorem cell14_arrivals :
    iter 139 54364761874 = 1 ∧ iter 169 489282856865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54364761874 ↔ P 489282856865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 54364761874 = iter 168 489282856865 := by
  decide +kernel
/-- Cell 16 at j = 2880: u = 27811 + 2880*131072 = 377515171, B = 217448738578, arrivals 217/133. -/
theorem cell16_arrivals :
    iter 217 217448738578 = 1 ∧ iter 133 1957038647201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217448738578 ↔ P 1957038647201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 217448738578 = iter 216 1957038647201 := by
  decide +kernel
/-- Cell 17 at j = 2880: u = 224419 + 2880*262144 = 755199139, B = 434994704146, arrivals 142/199. -/
theorem cell17_arrivals :
    iter 142 434994704146 = 1 ∧ iter 199 3914952337313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434994704146 ↔ P 3914952337313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 434994704146 ≠ iter k 3914952337313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2880: u = 93347 + 2880*524288 = 1510042787, B = 869784645394, arrivals 219/219. -/
theorem cell18_arrivals :
    iter 219 869784645394 = 1 ∧ iter 219 7828061808545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869784645394 ↔ P 7828061808545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 12286685. -/
theorem cell18_meet : iter 70 869784645394 = iter 70 7828061808545 := by
  decide +kernel
/-- Cell 28 at j = 2880: u = 409824419 + 2880*452984832 = 1305006140579, B = 751683536973586, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 751683536973586 = 1 ∧ iter 197 6765151832762273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751683536973586 ↔ P 6765151832762273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 297968475845. -/
theorem cell28_meet : iter 43 751683536973586 = iter 43 6765151832762273 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2880: [2, 6, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13275154 ≠ iter k 119476385 ∧
    iter k 212393746 ≠ iter k 1911543713 ∧
    iter k 27180953362 ≠ iter k 244628580257 ∧
    iter k 434994704146 ≠ iter k 3914952337313 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2880
