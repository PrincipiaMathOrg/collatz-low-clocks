set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3575.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3575, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3575 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3575.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3575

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










/-- Cell 0 at j = 3575: u = 0 + 3575*2 = 7150, B = 4118482, arrivals 103/138. -/
theorem cell0_arrivals :
    iter 103 4118482 = 1 ∧ iter 138 37066337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4118482 ↔ P 37066337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4118482 ≠ iter k 37066337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3575: u = 1 + 3575*4 = 14301, B = 8237458, arrivals 131/169. -/
theorem cell1_arrivals :
    iter 131 8237458 = 1 ∧ iter 169 74137121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8237458 ↔ P 74137121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8237458 = iter 168 74137121 := by
  decide +kernel
/-- Cell 2 at j = 3575: u = 7 + 3575*8 = 28607, B = 16477714, arrivals 132/113. -/
theorem cell2_arrivals :
    iter 132 16477714 = 1 ∧ iter 113 148299425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16477714 ↔ P 148299425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16477714 ≠ iter k 148299425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3575: u = 11 + 3575*16 = 57211, B = 32953618, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 32953618 = 1 ∧ iter 171 296582561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32953618 ↔ P 296582561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 182. -/
theorem cell3_meet : iter 111 32953618 = iter 111 296582561 := by
  decide +kernel
/-- Cell 4 at j = 3575: u = 19 + 3575*32 = 114419, B = 65905426, arrivals 134/96. -/
theorem cell4_arrivals :
    iter 134 65905426 = 1 ∧ iter 96 593148833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65905426 ↔ P 593148833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 65905426 = iter 133 593148833 := by
  decide +kernel
/-- Cell 5 at j = 3575: u = 3 + 3575*64 = 228803, B = 131790610, arrivals 135/173. -/
theorem cell5_arrivals :
    iter 135 131790610 = 1 ∧ iter 173 1186115489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131790610 ↔ P 1186115489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 131790610 = iter 172 1186115489 := by
  decide +kernel
/-- Cell 6 at j = 3575: u = 99 + 3575*128 = 457699, B = 263634706, arrivals 163/155. -/
theorem cell6_arrivals :
    iter 163 263634706 = 1 ∧ iter 155 2372712353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263634706 ↔ P 2372712353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 263634706 = iter 162 2372712353 := by
  decide +kernel
/-- Cell 7 at j = 3575: u = 35 + 3575*256 = 915235, B = 527175442, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 527175442 = 1 ∧ iter 99 4744578977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527175442 ↔ P 4744578977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 50, value 1190168. -/
theorem cell7_meet : iter 50 527175442 = iter 50 4744578977 := by
  decide +kernel
/-- Cell 8 at j = 3575: u = 419 + 3575*512 = 1830819, B = 1054551826, arrivals 138/222. -/
theorem cell8_arrivals :
    iter 138 1054551826 = 1 ∧ iter 222 9490966433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054551826 ↔ P 9490966433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 221, value 2. -/
theorem cell8_meet : iter 221 1054551826 = iter 221 9490966433 := by
  decide +kernel
/-- Cell 9 at j = 3575: u = 675 + 3575*1024 = 3661475, B = 2109009682, arrivals 166/147. -/
theorem cell9_arrivals :
    iter 166 2109009682 = 1 ∧ iter 147 18981087137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2109009682 ↔ P 18981087137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2109009682 ≠ iter k 18981087137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3575: u = 163 + 3575*2048 = 7321763, B = 4217335570, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4217335570 = 1 ∧ iter 167 37956020129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4217335570 ↔ P 37956020129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 692. -/
theorem cell10_meet : iter 143 4217335570 = iter 143 37956020129 := by
  decide +kernel
/-- Cell 11 at j = 3575: u = 1187 + 3575*4096 = 14644387, B = 8435166994, arrivals 160/152. -/
theorem cell11_arrivals :
    iter 160 8435166994 = 1 ∧ iter 152 75916502945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8435166994 ↔ P 75916502945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8435166994 = iter 159 75916502945 := by
  decide +kernel
/-- Cell 12 at j = 3575: u = 7331 + 3575*8192 = 29293731, B = 16873189138, arrivals 150/169. -/
theorem cell12_arrivals :
    iter 150 16873189138 = 1 ∧ iter 169 151858702241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16873189138 ↔ P 151858702241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16873189138 ≠ iter k 151858702241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3575: u = 3235 + 3575*16384 = 58576035, B = 33739796242, arrivals 105/170. -/
theorem cell13_arrivals :
    iter 105 33739796242 = 1 ∧ iter 170 303658166177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33739796242 ↔ P 303658166177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33739796242 ≠ iter k 303658166177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3575: u = 11427 + 3575*32768 = 117157027, B = 67482447634, arrivals 139/209. -/
theorem cell14_arrivals :
    iter 139 67482447634 = 1 ∧ iter 209 607342028705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67482447634 ↔ P 607342028705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 67482447634 = iter 208 607342028705 := by
  decide +kernel
/-- Cell 16 at j = 3575: u = 27811 + 3575*131072 = 468610211, B = 269919481618, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 269919481618 = 1 ∧ iter 173 2429275334561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269919481618 ↔ P 2429275334561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 225441155. -/
theorem cell16_meet : iter 34 269919481618 = iter 34 2429275334561 := by
  decide +kernel
/-- Cell 17 at j = 3575: u = 224419 + 3575*262144 = 937389219, B = 539936190226, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 539936190226 = 1 ∧ iter 185 4859425712033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539936190226 ↔ P 4859425712033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 73, value 317801. -/
theorem cell17_meet : iter 73 539936190226 = iter 73 4859425712033 := by
  decide +kernel
/-- Cell 18 at j = 3575: u = 93347 + 3575*524288 = 1874422947, B = 1079667617554, arrivals 167/175. -/
theorem cell18_arrivals :
    iter 167 1079667617554 = 1 ∧ iter 175 9717008557985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079667617554 ↔ P 9717008557985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1079667617554 = iter 174 9717008557985 := by
  decide +kernel
/-- Cell 28 at j = 3575: u = 409824419 + 3575*452984832 = 1619830598819, B = 933022424919826, arrivals 275/134. -/
theorem cell28_arrivals :
    iter 275 933022424919826 = 1 ∧ iter 134 8397201824278433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933022424919826 ↔ P 8397201824278433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 933022424919826 ≠ iter k 8397201824278433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3575: [0, 2, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4118482 ≠ iter k 37066337 ∧
    iter k 16477714 ≠ iter k 148299425 ∧
    iter k 2109009682 ≠ iter k 18981087137 ∧
    iter k 16873189138 ≠ iter k 151858702241 ∧
    iter k 33739796242 ≠ iter k 303658166177 ∧
    iter k 933022424919826 ≠ iter k 8397201824278433 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3575
