set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3737.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3737, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3737 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3737.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3737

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










/-- Cell 0 at j = 3737: u = 0 + 3737*2 = 7474, B = 4305106, arrivals 157/195. -/
theorem cell0_arrivals :
    iter 157 4305106 = 1 ∧ iter 195 38745953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4305106 ↔ P 38745953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4305106 = iter 194 38745953 := by
  decide +kernel
/-- Cell 1 at j = 3737: u = 1 + 3737*4 = 14949, B = 8610706, arrivals 82/223. -/
theorem cell1_arrivals :
    iter 82 8610706 = 1 ∧ iter 223 77496353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8610706 ↔ P 77496353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8610706 ≠ iter k 77496353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3737: u = 7 + 3737*8 = 29903, B = 17224210, arrivals 83/197. -/
theorem cell2_arrivals :
    iter 83 17224210 = 1 ∧ iter 197 155017889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17224210 ↔ P 155017889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 17224210 = iter 196 155017889 := by
  decide +kernel
/-- Cell 3 at j = 3737: u = 11 + 3737*16 = 59803, B = 34446610, arrivals 225/198. -/
theorem cell3_arrivals :
    iter 225 34446610 = 1 ∧ iter 198 310019489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34446610 ↔ P 310019489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34446610 ≠ iter k 310019489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3737: u = 19 + 3737*32 = 119603, B = 68891410, arrivals 199/161. -/
theorem cell4_arrivals :
    iter 199 68891410 = 1 ∧ iter 161 620022689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68891410 ↔ P 620022689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 68891410 = iter 198 620022689 := by
  decide +kernel
/-- Cell 5 at j = 3737: u = 3 + 3737*64 = 239171, B = 137762578, arrivals 208/200. -/
theorem cell5_arrivals :
    iter 208 137762578 = 1 ∧ iter 200 1239863201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137762578 ↔ P 1239863201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 137762578 = iter 207 1239863201 := by
  decide +kernel
/-- Cell 6 at j = 3737: u = 99 + 3737*128 = 478435, B = 275578642, arrivals 201/144. -/
theorem cell6_arrivals :
    iter 201 275578642 = 1 ∧ iter 144 2480207777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275578642 ↔ P 2480207777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 275578642 ≠ iter k 2480207777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3737: u = 35 + 3737*256 = 956707, B = 551063314, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 551063314 = 1 ∧ iter 126 4959569825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551063314 ↔ P 4959569825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 82752833. -/
theorem cell7_meet : iter 17 551063314 = iter 17 4959569825 := by
  decide +kernel
/-- Cell 8 at j = 3737: u = 419 + 3737*512 = 1913763, B = 1102327570, arrivals 203/92. -/
theorem cell8_arrivals :
    iter 203 1102327570 = 1 ∧ iter 92 9920948129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102327570 ↔ P 9920948129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1102327570 ≠ iter k 9920948129 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3737: u = 675 + 3737*1024 = 3827363, B = 2204561170, arrivals 158/166. -/
theorem cell9_arrivals :
    iter 158 2204561170 = 1 ∧ iter 166 19841050529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2204561170 ↔ P 19841050529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2204561170 = iter 165 19841050529 := by
  decide +kernel
/-- Cell 10 at j = 3737: u = 163 + 3737*2048 = 7653539, B = 4408438546, arrivals 205/232. -/
theorem cell10_arrivals :
    iter 205 4408438546 = 1 ∧ iter 232 39675946913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4408438546 ↔ P 39675946913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4408438546 ≠ iter k 39675946913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3737: u = 1187 + 3737*4096 = 15307939, B = 8817372946, arrivals 233/233. -/
theorem cell11_arrivals :
    iter 233 8817372946 = 1 ∧ iter 233 79356356513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8817372946 ↔ P 79356356513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 209476658. -/
theorem cell11_meet : iter 26 8817372946 = iter 26 79356356513 := by
  decide +kernel
/-- Cell 12 at j = 3737: u = 7331 + 3737*8192 = 30620835, B = 17637601042, arrivals 169/96. -/
theorem cell12_arrivals :
    iter 169 17637601042 = 1 ∧ iter 96 158738409377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17637601042 ↔ P 158738409377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17637601042 ≠ iter k 158738409377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3737: u = 3235 + 3737*16384 = 61230243, B = 35268620050, arrivals 132/230. -/
theorem cell13_arrivals :
    iter 132 35268620050 = 1 ∧ iter 230 317417580449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35268620050 ↔ P 317417580449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 35268620050 = iter 229 317417580449 := by
  decide +kernel
/-- Cell 14 at j = 3737: u = 11427 + 3737*32768 = 122465443, B = 70540095250, arrivals 236/236. -/
theorem cell14_arrivals :
    iter 236 70540095250 = 1 ∧ iter 236 634860857249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70540095250 ↔ P 634860857249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 7465007. -/
theorem cell14_meet : iter 56 70540095250 = iter 56 634860857249 := by
  decide +kernel
/-- Cell 16 at j = 3737: u = 27811 + 3737*131072 = 489843875, B = 282150072082, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 282150072082 = 1 ∧ iter 165 2539350648737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282150072082 ↔ P 2539350648737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 235656344. -/
theorem cell16_meet : iter 34 282150072082 = iter 34 2539350648737 := by
  decide +kernel
/-- Cell 17 at j = 3737: u = 224419 + 3737*262144 = 979856547, B = 564397371154, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 564397371154 = 1 ∧ iter 193 5079576340385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564397371154 ↔ P 5079576340385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 42, value 49717325. -/
theorem cell17_meet : iter 42 564397371154 = iter 42 5079576340385 := by
  decide +kernel
/-- Cell 18 at j = 3737: u = 93347 + 3737*524288 = 1959357603, B = 1128589979410, arrivals 240/240. -/
theorem cell18_arrivals :
    iter 240 1128589979410 = 1 ∧ iter 240 10157309814689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128589979410 ↔ P 10157309814689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 1010009. -/
theorem cell18_meet : iter 93 1128589979410 = iter 93 10157309814689 := by
  decide +kernel
/-- Cell 28 at j = 3737: u = 409824419 + 3737*452984832 = 1693214141603, B = 975291345563410, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 975291345563410 = 1 ∧ iter 188 8777622110070689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975291345563410 ↔ P 8777622110070689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 203644810469. -/
theorem cell28_meet : iter 36 975291345563410 = iter 36 8777622110070689 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3737: [1, 3, 6, 8, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8610706 ≠ iter k 77496353 ∧
    iter k 34446610 ≠ iter k 310019489 ∧
    iter k 275578642 ≠ iter k 2480207777 ∧
    iter k 1102327570 ≠ iter k 9920948129 ∧
    iter k 4408438546 ≠ iter k 39675946913 ∧
    iter k 17637601042 ≠ iter k 158738409377 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3737
