set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1213.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1213, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1213 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1213.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1213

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










/-- Cell 0 at j = 1213: u = 0 + 1213*2 = 2426, B = 1397458, arrivals 92/157. -/
theorem cell0_arrivals :
    iter 92 1397458 = 1 ∧ iter 157 12577121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1397458 ↔ P 12577121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1397458 ≠ iter k 12577121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1213: u = 1 + 1213*4 = 4853, B = 2795410, arrivals 58/58. -/
theorem cell1_arrivals :
    iter 58 2795410 = 1 ∧ iter 58 25158689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2795410 ↔ P 25158689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 1478. -/
theorem cell1_meet : iter 41 2795410 = iter 41 25158689 := by
  decide +kernel
/-- Cell 2 at j = 1213: u = 7 + 1213*8 = 9711, B = 5593618, arrivals 113/178. -/
theorem cell2_arrivals :
    iter 113 5593618 = 1 ∧ iter 178 50342561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5593618 ↔ P 50342561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5593618 ≠ iter k 50342561 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1213: u = 11 + 1213*16 = 19419, B = 11185426, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 11185426 = 1 ∧ iter 152 100668833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11185426 ↔ P 100668833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 672644. -/
theorem cell3_meet : iter 31 11185426 = iter 31 100668833 := by
  decide +kernel
/-- Cell 4 at j = 1213: u = 19 + 1213*32 = 38835, B = 22369042, arrivals 58/123. -/
theorem cell4_arrivals :
    iter 58 22369042 = 1 ∧ iter 123 201321377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22369042 ↔ P 201321377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22369042 ≠ iter k 201321377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1213: u = 3 + 1213*64 = 77635, B = 44717842, arrivals 97/116. -/
theorem cell5_arrivals :
    iter 97 44717842 = 1 ∧ iter 116 402460577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44717842 ↔ P 402460577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44717842 ≠ iter k 402460577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1213: u = 99 + 1213*128 = 155363, B = 89489170, arrivals 79/155. -/
theorem cell6_arrivals :
    iter 79 89489170 = 1 ∧ iter 155 805402529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89489170 ↔ P 805402529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 89489170 = iter 154 805402529 := by
  decide +kernel
/-- Cell 7 at j = 1213: u = 35 + 1213*256 = 310563, B = 178884370, arrivals 64/99. -/
theorem cell7_arrivals :
    iter 64 178884370 = 1 ∧ iter 99 1609959329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178884370 ↔ P 1609959329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 178884370 ≠ iter k 1609959329 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1213: u = 419 + 1213*512 = 621475, B = 357969682, arrivals 81/100. -/
theorem cell8_arrivals :
    iter 81 357969682 = 1 ∧ iter 100 3221727137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357969682 ↔ P 3221727137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 357969682 ≠ iter k 3221727137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1213: u = 675 + 1213*1024 = 1242787, B = 715845394, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 715845394 = 1 ∧ iter 185 6442608545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715845394 ↔ P 6442608545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 8503265. -/
theorem cell9_meet : iter 27 715845394 = iter 27 6442608545 := by
  decide +kernel
/-- Cell 10 at j = 1213: u = 163 + 1213*2048 = 2484387, B = 1431006994, arrivals 205/102. -/
theorem cell10_arrivals :
    iter 205 1431006994 = 1 ∧ iter 102 12879062945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1431006994 ↔ P 12879062945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1431006994 ≠ iter k 12879062945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1213: u = 1187 + 1213*4096 = 4969635, B = 2862509842, arrivals 168/122. -/
theorem cell11_arrivals :
    iter 168 2862509842 = 1 ∧ iter 122 25762588577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2862509842 ↔ P 25762588577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 2862509842 = iter 167 25762588577 := by
  decide +kernel
/-- Cell 12 at j = 1213: u = 7331 + 1213*8192 = 9944227, B = 5727874834, arrivals 183/264. -/
theorem cell12_arrivals :
    iter 183 5727874834 = 1 ∧ iter 264 51550873505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5727874834 ↔ P 51550873505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5727874834 ≠ iter k 51550873505 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1213: u = 3235 + 1213*16384 = 19877027, B = 11449167634, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 11449167634 = 1 ∧ iter 162 103042508705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11449167634 ↔ P 103042508705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 48410318. -/
theorem cell13_meet : iter 38 11449167634 = iter 38 103042508705 := by
  decide +kernel
/-- Cell 14 at j = 1213: u = 11427 + 1213*32768 = 39759011, B = 22901190418, arrivals 171/171. -/
theorem cell14_arrivals :
    iter 171 22901190418 = 1 ∧ iter 171 206110713761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22901190418 ↔ P 206110713761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 115, value 23372. -/
theorem cell14_meet : iter 115 22901190418 = iter 115 206110713761 := by
  decide +kernel
/-- Cell 16 at j = 1213: u = 27811 + 1213*131072 = 159018147, B = 91594452754, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 91594452754 = 1 ∧ iter 211 824350074785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91594452754 ↔ P 824350074785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 20. -/
theorem cell16_meet : iter 205 91594452754 = iter 205 824350074785 := by
  decide +kernel
/-- Cell 17 at j = 1213: u = 224419 + 1213*262144 = 318205091, B = 183286132498, arrivals 90/212. -/
theorem cell17_arrivals :
    iter 90 183286132498 = 1 ∧ iter 212 1649575192481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183286132498 ↔ P 1649575192481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 183286132498 = iter 211 1649575192481 := by
  decide +kernel
/-- Cell 18 at j = 1213: u = 93347 + 1213*524288 = 636054691, B = 366367502098, arrivals 194/213. -/
theorem cell18_arrivals :
    iter 194 366367502098 = 1 ∧ iter 213 3297307518881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366367502098 ↔ P 3297307518881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 366367502098 ≠ iter k 3297307518881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1213: u = 409824419 + 1213*452984832 = 549880425635, B = 316731125165842, arrivals 145/275. -/
theorem cell28_arrivals :
    iter 145 316731125165842 = 1 ∧ iter 275 2850580126492577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316731125165842 ↔ P 2850580126492577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 316731125165842 = iter 274 2850580126492577 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1213: [0, 2, 4, 5, 7, 8, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1397458 ≠ iter k 12577121 ∧
    iter k 5593618 ≠ iter k 50342561 ∧
    iter k 22369042 ≠ iter k 201321377 ∧
    iter k 44717842 ≠ iter k 402460577 ∧
    iter k 178884370 ≠ iter k 1609959329 ∧
    iter k 357969682 ≠ iter k 3221727137 ∧
    iter k 1431006994 ≠ iter k 12879062945 ∧
    iter k 5727874834 ≠ iter k 51550873505 ∧
    iter k 366367502098 ≠ iter k 3297307518881 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1213
