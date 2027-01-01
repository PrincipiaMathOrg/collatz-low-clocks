set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 734.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 734, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 734 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 734.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ734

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










/-- Cell 0 at j = 734: u = 0 + 734*2 = 1468, B = 845650, arrivals 88/88. -/
theorem cell0_arrivals :
    iter 88 845650 = 1 ∧ iter 88 7610849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845650 ↔ P 7610849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 18, value 190487. -/
theorem cell0_meet : iter 18 845650 = iter 18 7610849 := by
  decide +kernel
/-- Cell 1 at j = 734: u = 1 + 734*4 = 2937, B = 1691794, arrivals 89/73. -/
theorem cell1_arrivals :
    iter 89 1691794 = 1 ∧ iter 73 15226145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1691794 ↔ P 15226145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 1691794 = iter 88 15226145 := by
  decide +kernel
/-- Cell 2 at j = 734: u = 7 + 734*8 = 5879, B = 3386386, arrivals 106/190. -/
theorem cell2_arrivals :
    iter 106 3386386 = 1 ∧ iter 190 30477473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3386386 ↔ P 30477473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 189, value 2. -/
theorem cell2_meet : iter 189 3386386 = iter 189 30477473 := by
  decide +kernel
/-- Cell 3 at j = 734: u = 11 + 734*16 = 11755, B = 6770962, arrivals 202/75. -/
theorem cell3_arrivals :
    iter 202 6770962 = 1 ∧ iter 75 60938657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6770962 ↔ P 60938657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6770962 ≠ iter k 60938657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 734: u = 19 + 734*32 = 23507, B = 13540114, arrivals 108/100. -/
theorem cell4_arrivals :
    iter 108 13540114 = 1 ∧ iter 100 121861025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13540114 ↔ P 121861025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 13540114 = iter 107 121861025 := by
  decide +kernel
/-- Cell 5 at j = 734: u = 3 + 734*64 = 46979, B = 27059986, arrivals 166/147. -/
theorem cell5_arrivals :
    iter 166 27059986 = 1 ∧ iter 147 243539873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27059986 ↔ P 243539873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 27059986 ≠ iter k 243539873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 734: u = 99 + 734*128 = 94051, B = 54173458, arrivals 94/102. -/
theorem cell6_arrivals :
    iter 94 54173458 = 1 ∧ iter 102 487561121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54173458 ↔ P 487561121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 101, value 2. -/
theorem cell6_meet : iter 101 54173458 = iter 101 487561121 := by
  decide +kernel
/-- Cell 7 at j = 734: u = 35 + 734*256 = 187939, B = 108252946, arrivals 168/111. -/
theorem cell7_arrivals :
    iter 168 108252946 = 1 ∧ iter 111 974276513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108252946 ↔ P 974276513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 108252946 ≠ iter k 974276513 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 734: u = 419 + 734*512 = 376227, B = 216706834, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 216706834 = 1 ∧ iter 96 1950361505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216706834 ↔ P 1950361505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 24407048. -/
theorem cell8_meet : iter 19 216706834 = iter 19 1950361505 := by
  decide +kernel
/-- Cell 9 at j = 734: u = 675 + 734*1024 = 752291, B = 433319698, arrivals 105/113. -/
theorem cell9_arrivals :
    iter 105 433319698 = 1 ∧ iter 113 3899877281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433319698 ↔ P 3899877281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 433319698 = iter 112 3899877281 := by
  decide +kernel
/-- Cell 10 at j = 734: u = 163 + 734*2048 = 1503395, B = 865955602, arrivals 82/190. -/
theorem cell10_arrivals :
    iter 82 865955602 = 1 ∧ iter 190 7793600417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865955602 ↔ P 7793600417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 865955602 = iter 189 7793600417 := by
  decide +kernel
/-- Cell 11 at j = 734: u = 1187 + 734*4096 = 3007651, B = 1732407058, arrivals 172/83. -/
theorem cell11_arrivals :
    iter 172 1732407058 = 1 ∧ iter 83 15591663521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1732407058 ↔ P 15591663521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1732407058 ≠ iter k 15591663521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 734: u = 7331 + 734*8192 = 6020259, B = 3467669266, arrivals 84/138. -/
theorem cell12_arrivals :
    iter 84 3467669266 = 1 ∧ iter 138 31209023393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3467669266 ↔ P 31209023393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 3467669266 = iter 137 31209023393 := by
  decide +kernel
/-- Cell 13 at j = 734: u = 3235 + 734*16384 = 12029091, B = 6928756498, arrivals 85/85. -/
theorem cell13_arrivals :
    iter 85 6928756498 = 1 ∧ iter 85 62358808481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6928756498 ↔ P 62358808481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 1738064. -/
theorem cell13_meet : iter 50 6928756498 = iter 50 62358808481 := by
  decide +kernel
/-- Cell 14 at j = 734: u = 11427 + 734*32768 = 24063139, B = 13860368146, arrivals 86/183. -/
theorem cell14_arrivals :
    iter 86 13860368146 = 1 ∧ iter 183 124743313313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13860368146 ↔ P 124743313313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13860368146 ≠ iter k 124743313313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 734: u = 27811 + 734*131072 = 96234659, B = 55431163666, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 55431163666 = 1 ∧ iter 158 498880472993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55431163666 ↔ P 498880472993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 4399562. -/
theorem cell16_meet : iter 58 55431163666 = iter 58 498880472993 := by
  decide +kernel
/-- Cell 17 at j = 734: u = 224419 + 734*262144 = 192638115, B = 110959554322, arrivals 121/159. -/
theorem cell17_arrivals :
    iter 121 110959554322 = 1 ∧ iter 159 998635988897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110959554322 ↔ P 998635988897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 110959554322 = iter 158 998635988897 := by
  decide +kernel
/-- Cell 18 at j = 734: u = 93347 + 734*524288 = 384920739, B = 221714345746, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 221714345746 = 1 ∧ iter 187 1995429111713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221714345746 ↔ P 1995429111713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 422338256. -/
theorem cell18_meet : iter 55 221714345746 = iter 55 1995429111713 := by
  decide +kernel
/-- Cell 28 at j = 734: u = 409824419 + 734*452984832 = 332900691107, B = 191750798077714, arrivals 165/249. -/
theorem cell28_arrivals :
    iter 165 191750798077714 = 1 ∧ iter 249 1725757182699425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191750798077714 ↔ P 1725757182699425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 191750798077714 = iter 248 1725757182699425 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 734: [3, 5, 7, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6770962 ≠ iter k 60938657 ∧
    iter k 27059986 ≠ iter k 243539873 ∧
    iter k 108252946 ≠ iter k 974276513 ∧
    iter k 1732407058 ≠ iter k 15591663521 ∧
    iter k 13860368146 ≠ iter k 124743313313 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ734
