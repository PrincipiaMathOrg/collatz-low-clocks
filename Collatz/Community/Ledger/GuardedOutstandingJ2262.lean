set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2262.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2262, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2262 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2262.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2262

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










/-- Cell 0 at j = 2262: u = 0 + 2262*2 = 4524, B = 2605906, arrivals 169/150. -/
theorem cell0_arrivals :
    iter 169 2605906 = 1 ∧ iter 150 23453153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2605906 ↔ P 23453153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2605906 ≠ iter k 23453153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2262: u = 1 + 2262*4 = 9049, B = 5212306, arrivals 143/143. -/
theorem cell1_arrivals :
    iter 143 5212306 = 1 ∧ iter 143 46910753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5212306 ↔ P 46910753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 557237. -/
theorem cell1_meet : iter 27 5212306 = iter 27 46910753 := by
  decide +kernel
/-- Cell 2 at j = 2262: u = 7 + 2262*8 = 18103, B = 10427410, arrivals 106/133. -/
theorem cell2_arrivals :
    iter 106 10427410 = 1 ∧ iter 133 93846689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10427410 ↔ P 93846689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10427410 ≠ iter k 93846689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2262: u = 11 + 2262*16 = 36203, B = 20853010, arrivals 126/191. -/
theorem cell3_arrivals :
    iter 126 20853010 = 1 ∧ iter 191 187677089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20853010 ↔ P 187677089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20853010 ≠ iter k 187677089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2262: u = 19 + 2262*32 = 72403, B = 41704210, arrivals 138/138. -/
theorem cell4_arrivals :
    iter 138 41704210 = 1 ∧ iter 138 375337889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41704210 ↔ P 375337889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 1072460. -/
theorem cell4_meet : iter 56 41704210 = iter 56 375337889 := by
  decide +kernel
/-- Cell 5 at j = 2262: u = 3 + 2262*64 = 144771, B = 83388178, arrivals 147/155. -/
theorem cell5_arrivals :
    iter 147 83388178 = 1 ∧ iter 155 750493601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83388178 ↔ P 750493601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 83388178 = iter 154 750493601 := by
  decide +kernel
/-- Cell 6 at j = 2262: u = 99 + 2262*128 = 289635, B = 166829842, arrivals 167/110. -/
theorem cell6_arrivals :
    iter 167 166829842 = 1 ∧ iter 110 1501468577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166829842 ↔ P 1501468577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166829842 ≠ iter k 1501468577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2262: u = 35 + 2262*256 = 579107, B = 333565714, arrivals 149/138. -/
theorem cell7_arrivals :
    iter 149 333565714 = 1 ∧ iter 138 3002091425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333565714 ↔ P 3002091425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 333565714 ≠ iter k 3002091425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2262: u = 419 + 2262*512 = 1158563, B = 667332370, arrivals 242/139. -/
theorem cell8_arrivals :
    iter 242 667332370 = 1 ∧ iter 139 6005991329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667332370 ↔ P 6005991329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 667332370 ≠ iter k 6005991329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2262: u = 675 + 2262*1024 = 2316963, B = 1334570770, arrivals 94/216. -/
theorem cell9_arrivals :
    iter 94 1334570770 = 1 ∧ iter 216 12011136929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1334570770 ↔ P 12011136929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 1334570770 = iter 215 12011136929 := by
  decide +kernel
/-- Cell 10 at j = 2262: u = 163 + 2262*2048 = 4632739, B = 2668457746, arrivals 141/179. -/
theorem cell10_arrivals :
    iter 141 2668457746 = 1 ∧ iter 179 24016119713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2668457746 ↔ P 24016119713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2668457746 = iter 178 24016119713 := by
  decide +kernel
/-- Cell 11 at j = 2262: u = 1187 + 2262*4096 = 9266339, B = 5337411346, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5337411346 = 1 ∧ iter 199 48036702113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5337411346 ↔ P 48036702113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 50778191. -/
theorem cell11_meet : iter 40 5337411346 = iter 40 48036702113 := by
  decide +kernel
/-- Cell 12 at j = 2262: u = 7331 + 2262*8192 = 18537635, B = 10677677842, arrivals 146/181. -/
theorem cell12_arrivals :
    iter 146 10677677842 = 1 ∧ iter 181 96099100577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10677677842 ↔ P 96099100577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10677677842 ≠ iter k 96099100577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2262: u = 3235 + 2262*16384 = 37063843, B = 21348773650, arrivals 201/174. -/
theorem cell13_arrivals :
    iter 201 21348773650 = 1 ∧ iter 174 192138962849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21348773650 ↔ P 192138962849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21348773650 ≠ iter k 192138962849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2262: u = 11427 + 2262*32768 = 74132643, B = 42700402450, arrivals 148/164. -/
theorem cell14_arrivals :
    iter 148 42700402450 = 1 ∧ iter 164 384303622049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42700402450 ↔ P 384303622049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 42700402450 = iter 163 384303622049 := by
  decide +kernel
/-- Cell 16 at j = 2262: u = 27811 + 2262*131072 = 296512675, B = 170791300882, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 170791300882 = 1 ∧ iter 158 1537121707937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170791300882 ↔ P 1537121707937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 9929. -/
theorem cell16_meet : iter 70 170791300882 = iter 70 1537121707937 := by
  decide +kernel
/-- Cell 17 at j = 2262: u = 224419 + 2262*262144 = 593194147, B = 341679828754, arrivals 148/224. -/
theorem cell17_arrivals :
    iter 148 341679828754 = 1 ∧ iter 224 3075118458785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341679828754 ↔ P 3075118458785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 341679828754 = iter 223 3075118458785 := by
  decide +kernel
/-- Cell 18 at j = 2262: u = 93347 + 2262*524288 = 1186032803, B = 683154894610, arrivals 244/206. -/
theorem cell18_arrivals :
    iter 244 683154894610 = 1 ∧ iter 206 6148394051489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683154894610 ↔ P 6148394051489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 683154894610 = iter 243 6148394051489 := by
  decide +kernel
/-- Cell 28 at j = 2262: u = 409824419 + 2262*452984832 = 1025061514403, B = 590435432296210, arrivals 268/173. -/
theorem cell28_arrivals :
    iter 268 590435432296210 = 1 ∧ iter 173 5313918890665889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590435432296210 ↔ P 5313918890665889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 590435432296210 ≠ iter k 5313918890665889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2262: [0, 2, 3, 6, 7, 8, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2605906 ≠ iter k 23453153 ∧
    iter k 10427410 ≠ iter k 93846689 ∧
    iter k 20853010 ≠ iter k 187677089 ∧
    iter k 166829842 ≠ iter k 1501468577 ∧
    iter k 333565714 ≠ iter k 3002091425 ∧
    iter k 667332370 ≠ iter k 6005991329 ∧
    iter k 10677677842 ≠ iter k 96099100577 ∧
    iter k 21348773650 ≠ iter k 192138962849 ∧
    iter k 590435432296210 ≠ iter k 5313918890665889 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2262
