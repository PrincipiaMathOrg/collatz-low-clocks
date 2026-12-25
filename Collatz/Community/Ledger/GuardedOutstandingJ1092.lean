set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1092.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1092, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1092 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1092.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1092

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










/-- Cell 0 at j = 1092: u = 0 + 1092*2 = 2184, B = 1258066, arrivals 76/114. -/
theorem cell0_arrivals :
    iter 76 1258066 = 1 ∧ iter 114 11322593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258066 ↔ P 11322593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 1258066 = iter 113 11322593 := by
  decide +kernel
/-- Cell 1 at j = 1092: u = 1 + 1092*4 = 4369, B = 2516626, arrivals 96/77. -/
theorem cell1_arrivals :
    iter 96 2516626 = 1 ∧ iter 77 22649633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2516626 ↔ P 22649633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2516626 ≠ iter k 22649633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1092: u = 7 + 1092*8 = 8743, B = 5036050, arrivals 78/162. -/
theorem cell2_arrivals :
    iter 78 5036050 = 1 ∧ iter 162 45324449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5036050 ↔ P 45324449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 5036050 = iter 161 45324449 := by
  decide +kernel
/-- Cell 3 at j = 1092: u = 11 + 1092*16 = 17483, B = 10070290, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 10070290 = 1 ∧ iter 163 90632609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10070290 ↔ P 90632609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 36789167. -/
theorem cell3_meet : iter 33 10070290 = iter 33 90632609 := by
  decide +kernel
/-- Cell 4 at j = 1092: u = 19 + 1092*32 = 34963, B = 20138770, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 20138770 = 1 ∧ iter 80 181248929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20138770 ↔ P 181248929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 31934. -/
theorem cell4_meet : iter 41 20138770 = iter 41 181248929 := by
  decide +kernel
/-- Cell 5 at j = 1092: u = 3 + 1092*64 = 69891, B = 40257298, arrivals 146/138. -/
theorem cell5_arrivals :
    iter 146 40257298 = 1 ∧ iter 138 362315681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40257298 ↔ P 362315681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 40257298 = iter 145 362315681 := by
  decide +kernel
/-- Cell 6 at j = 1092: u = 99 + 1092*128 = 139875, B = 80568082, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 80568082 = 1 ∧ iter 82 725112737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80568082 ↔ P 725112737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 7985. -/
theorem cell6_meet : iter 45 80568082 = iter 45 725112737 := by
  decide +kernel
/-- Cell 7 at j = 1092: u = 35 + 1092*256 = 279587, B = 161042194, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 161042194 = 1 ∧ iter 148 1449379745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161042194 ↔ P 1449379745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16122404. -/
theorem cell7_meet : iter 16 161042194 = iter 16 1449379745 := by
  decide +kernel
/-- Cell 8 at j = 1092: u = 419 + 1092*512 = 559523, B = 322285330, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 322285330 = 1 ∧ iter 141 2900567969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322285330 ↔ P 2900567969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 40, value 340679. -/
theorem cell8_meet : iter 40 322285330 = iter 40 2900567969 := by
  decide +kernel
/-- Cell 9 at j = 1092: u = 675 + 1092*1024 = 1118883, B = 644476690, arrivals 188/226. -/
theorem cell9_arrivals :
    iter 188 644476690 = 1 ∧ iter 226 5800290209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644476690 ↔ P 5800290209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 644476690 = iter 225 5800290209 := by
  decide +kernel
/-- Cell 10 at j = 1092: u = 163 + 1092*2048 = 2236579, B = 1288269586, arrivals 113/181. -/
theorem cell10_arrivals :
    iter 113 1288269586 = 1 ∧ iter 181 11594426273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1288269586 ↔ P 11594426273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 1288269586 = iter 180 11594426273 := by
  decide +kernel
/-- Cell 11 at j = 1092: u = 1187 + 1092*4096 = 4474019, B = 2577035026, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 2577035026 = 1 ∧ iter 114 23193315233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2577035026 ↔ P 23193315233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 61223303. -/
theorem cell11_meet : iter 26 2577035026 = iter 26 23193315233 := by
  decide +kernel
/-- Cell 12 at j = 1092: u = 7331 + 1092*8192 = 8952995, B = 5156925202, arrivals 88/172. -/
theorem cell12_arrivals :
    iter 88 5156925202 = 1 ∧ iter 172 46412326817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5156925202 ↔ P 46412326817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 5156925202 = iter 171 46412326817 := by
  decide +kernel
/-- Cell 13 at j = 1092: u = 3235 + 1092*16384 = 17894563, B = 10307268370, arrivals 154/165. -/
theorem cell13_arrivals :
    iter 154 10307268370 = 1 ∧ iter 165 92765415329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10307268370 ↔ P 92765415329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10307268370 ≠ iter k 92765415329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1092: u = 11427 + 1092*32768 = 35794083, B = 20617391890, arrivals 231/166. -/
theorem cell14_arrivals :
    iter 231 20617391890 = 1 ∧ iter 166 185556527009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20617391890 ↔ P 185556527009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20617391890 ≠ iter k 185556527009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1092: u = 27811 + 1092*131072 = 143158435, B = 82459258642, arrivals 130/122. -/
theorem cell16_arrivals :
    iter 130 82459258642 = 1 ∧ iter 122 742133327777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82459258642 ↔ P 742133327777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 82459258642 = iter 129 742133327777 := by
  decide +kernel
/-- Cell 17 at j = 1092: u = 224419 + 1092*262144 = 286485667, B = 165015744274, arrivals 150/204. -/
theorem cell17_arrivals :
    iter 150 165015744274 = 1 ∧ iter 204 1485141698465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165015744274 ↔ P 1485141698465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 165015744274 = iter 203 1485141698465 := by
  decide +kernel
/-- Cell 18 at j = 1092: u = 93347 + 1092*524288 = 572615843, B = 329826725650, arrivals 262/262. -/
theorem cell18_arrivals :
    iter 262 329826725650 = 1 ∧ iter 262 2968440530849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329826725650 ↔ P 2968440530849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 79877. -/
theorem cell18_meet : iter 125 329826725650 = iter 125 2968440530849 := by
  decide +kernel
/-- Cell 28 at j = 1092: u = 409824419 + 1092*452984832 = 495069260963, B = 285159894314770, arrivals 278/286. -/
theorem cell28_arrivals :
    iter 278 285159894314770 = 1 ∧ iter 286 2566439048832929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285159894314770 ↔ P 2566439048832929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 285, value 2. -/
theorem cell28_meet : iter 285 285159894314770 = iter 285 2566439048832929 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1092: [1, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2516626 ≠ iter k 22649633 ∧
    iter k 10307268370 ≠ iter k 92765415329 ∧
    iter k 20617391890 ≠ iter k 185556527009 :=
  ⟨cell1_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1092
