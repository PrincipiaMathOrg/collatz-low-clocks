set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2999.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2999, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2999 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2999.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2999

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










/-- Cell 0 at j = 2999: u = 0 + 2999*2 = 5998, B = 3454930, arrivals 144/171. -/
theorem cell0_arrivals :
    iter 144 3454930 = 1 ∧ iter 171 31094369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3454930 ↔ P 31094369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3454930 ≠ iter k 31094369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2999: u = 1 + 2999*4 = 11997, B = 6910354, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 6910354 = 1 ∧ iter 145 62193185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6910354 ↔ P 62193185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 47. -/
theorem cell1_meet : iter 79 6910354 = iter 79 62193185 := by
  decide +kernel
/-- Cell 2 at j = 2999: u = 7 + 2999*8 = 23999, B = 13823506, arrivals 100/73. -/
theorem cell2_arrivals :
    iter 100 13823506 = 1 ∧ iter 73 124411553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13823506 ↔ P 124411553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13823506 ≠ iter k 124411553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2999: u = 11 + 2999*16 = 47995, B = 27645202, arrivals 155/147. -/
theorem cell3_arrivals :
    iter 155 27645202 = 1 ∧ iter 147 248806817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27645202 ↔ P 248806817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 27645202 = iter 154 248806817 := by
  decide +kernel
/-- Cell 4 at j = 2999: u = 19 + 2999*32 = 95987, B = 55288594, arrivals 148/75. -/
theorem cell4_arrivals :
    iter 148 55288594 = 1 ∧ iter 75 497597345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55288594 ↔ P 497597345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55288594 ≠ iter k 497597345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2999: u = 3 + 2999*64 = 191939, B = 110556946, arrivals 76/76. -/
theorem cell5_arrivals :
    iter 76 110556946 = 1 ∧ iter 76 995012513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110556946 ↔ P 995012513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 887456. -/
theorem cell5_meet : iter 45 110556946 = iter 45 995012513 := by
  decide +kernel
/-- Cell 6 at j = 2999: u = 99 + 2999*128 = 383971, B = 221167378, arrivals 196/77. -/
theorem cell6_arrivals :
    iter 196 221167378 = 1 ∧ iter 77 1990506401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221167378 ↔ P 1990506401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 221167378 ≠ iter k 1990506401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2999: u = 35 + 2999*256 = 767779, B = 442240786, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 442240786 = 1 ∧ iter 113 3980167073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442240786 ↔ P 3980167073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 89756120. -/
theorem cell7_meet : iter 34 442240786 = iter 34 3980167073 := by
  decide +kernel
/-- Cell 8 at j = 2999: u = 419 + 2999*512 = 1535907, B = 884682514, arrivals 198/198. -/
theorem cell8_arrivals :
    iter 198 884682514 = 1 ∧ iter 198 7962142625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884682514 ↔ P 7962142625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 87, value 50672. -/
theorem cell8_meet : iter 87 884682514 = iter 87 7962142625 := by
  decide +kernel
/-- Cell 9 at j = 2999: u = 675 + 2999*1024 = 3071651, B = 1769271058, arrivals 210/107. -/
theorem cell9_arrivals :
    iter 210 1769271058 = 1 ∧ iter 107 15923439521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1769271058 ↔ P 15923439521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1769271058 ≠ iter k 15923439521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2999: u = 163 + 2999*2048 = 6142115, B = 3537858322, arrivals 181/200. -/
theorem cell10_arrivals :
    iter 181 3537858322 = 1 ∧ iter 200 31840724897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3537858322 ↔ P 31840724897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3537858322 ≠ iter k 31840724897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2999: u = 1187 + 2999*4096 = 12285091, B = 7076212498, arrivals 201/155. -/
theorem cell11_arrivals :
    iter 201 7076212498 = 1 ∧ iter 155 63685912481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7076212498 ↔ P 63685912481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7076212498 = iter 200 63685912481 := by
  decide +kernel
/-- Cell 12 at j = 2999: u = 7331 + 2999*8192 = 24575139, B = 14155280146, arrivals 110/110. -/
theorem cell12_arrivals :
    iter 110 14155280146 = 1 ∧ iter 110 127397521313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14155280146 ↔ P 127397521313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 87, value 10010. -/
theorem cell12_meet : iter 87 14155280146 = iter 87 127397521313 := by
  decide +kernel
/-- Cell 13 at j = 2999: u = 3235 + 2999*16384 = 49138851, B = 28303978258, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 28303978258 = 1 ∧ iter 133 254735804321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28303978258 ↔ P 254735804321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 18933311. -/
theorem cell13_meet : iter 47 28303978258 = iter 47 254735804321 := by
  decide +kernel
/-- Cell 14 at j = 2999: u = 11427 + 2999*32768 = 98282659, B = 56610811666, arrivals 234/215. -/
theorem cell14_arrivals :
    iter 234 56610811666 = 1 ∧ iter 215 509497304993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56610811666 ↔ P 509497304993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56610811666 ≠ iter k 509497304993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2999: u = 27811 + 2999*131072 = 393112739, B = 226432937746, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 226432937746 = 1 ∧ iter 198 2037896439713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226432937746 ↔ P 2037896439713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 378240968. -/
theorem cell16_meet : iter 33 226432937746 = iter 33 2037896439713 := by
  decide +kernel
/-- Cell 17 at j = 2999: u = 224419 + 2999*262144 = 786394275, B = 452963102482, arrivals 188/221. -/
theorem cell17_arrivals :
    iter 188 452963102482 = 1 ∧ iter 221 4076667922337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452963102482 ↔ P 4076667922337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 452963102482 ≠ iter k 4076667922337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2999: u = 93347 + 2999*524288 = 1572433059, B = 905721442066, arrivals 181/124. -/
theorem cell18_arrivals :
    iter 181 905721442066 = 1 ∧ iter 124 8151492978593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905721442066 ↔ P 8151492978593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 905721442066 ≠ iter k 8151492978593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2999: u = 409824419 + 2999*452984832 = 1358911335587, B = 782732929298194, arrivals 175/178. -/
theorem cell28_arrivals :
    iter 175 782732929298194 = 1 ∧ iter 178 7044596363683745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782732929298194 ↔ P 7044596363683745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 782732929298194 ≠ iter k 7044596363683745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2999: [0, 2, 4, 6, 9, 10, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3454930 ≠ iter k 31094369 ∧
    iter k 13823506 ≠ iter k 124411553 ∧
    iter k 55288594 ≠ iter k 497597345 ∧
    iter k 221167378 ≠ iter k 1990506401 ∧
    iter k 1769271058 ≠ iter k 15923439521 ∧
    iter k 3537858322 ≠ iter k 31840724897 ∧
    iter k 56610811666 ≠ iter k 509497304993 ∧
    iter k 452963102482 ≠ iter k 4076667922337 ∧
    iter k 905721442066 ≠ iter k 8151492978593 ∧
    iter k 782732929298194 ≠ iter k 7044596363683745 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2999
