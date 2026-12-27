set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2882.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2882, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2882 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2882.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2882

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










/-- Cell 0 at j = 2882: u = 0 + 2882*2 = 5764, B = 3320146, arrivals 93/163. -/
theorem cell0_arrivals :
    iter 93 3320146 = 1 ∧ iter 163 29881313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3320146 ↔ P 29881313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3320146 = iter 162 29881313 := by
  decide +kernel
/-- Cell 1 at j = 2882: u = 1 + 2882*4 = 11529, B = 6640786, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 6640786 = 1 ∧ iter 110 59767073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6640786 ↔ P 59767073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 399350. -/
theorem cell1_meet : iter 31 6640786 = iter 31 59767073 := by
  decide +kernel
/-- Cell 2 at j = 2882: u = 7 + 2882*8 = 23063, B = 13284370, arrivals 111/73. -/
theorem cell2_arrivals :
    iter 111 13284370 = 1 ∧ iter 73 119559329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13284370 ↔ P 119559329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 13284370 = iter 110 119559329 := by
  decide +kernel
/-- Cell 3 at j = 2882: u = 11 + 2882*16 = 46123, B = 26566930, arrivals 120/158. -/
theorem cell3_arrivals :
    iter 120 26566930 = 1 ∧ iter 158 239102369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26566930 ↔ P 239102369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 26566930 = iter 157 239102369 := by
  decide +kernel
/-- Cell 4 at j = 2882: u = 19 + 2882*32 = 92243, B = 53132050, arrivals 75/102. -/
theorem cell4_arrivals :
    iter 75 53132050 = 1 ∧ iter 102 478188449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53132050 ↔ P 478188449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53132050 ≠ iter k 478188449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2882: u = 3 + 2882*64 = 184451, B = 106243858, arrivals 217/214. -/
theorem cell5_arrivals :
    iter 217 106243858 = 1 ∧ iter 214 956194721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106243858 ↔ P 956194721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106243858 ≠ iter k 956194721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2882: u = 99 + 2882*128 = 368995, B = 212541202, arrivals 226/104. -/
theorem cell6_arrivals :
    iter 226 212541202 = 1 ∧ iter 104 1912870817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212541202 ↔ P 1912870817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 212541202 = iter 225 1912870817 := by
  decide +kernel
/-- Cell 7 at j = 2882: u = 35 + 2882*256 = 737827, B = 424988434, arrivals 100/170. -/
theorem cell7_arrivals :
    iter 100 424988434 = 1 ∧ iter 170 3824895905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424988434 ↔ P 3824895905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 424988434 = iter 169 3824895905 := by
  decide +kernel
/-- Cell 8 at j = 2882: u = 419 + 2882*512 = 1476003, B = 850177810, arrivals 209/101. -/
theorem cell8_arrivals :
    iter 209 850177810 = 1 ∧ iter 101 7651600289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850177810 ↔ P 7651600289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 208, value 2. -/
theorem cell8_meet : iter 208 850177810 = iter 208 7651600289 := by
  decide +kernel
/-- Cell 9 at j = 2882: u = 675 + 2882*1024 = 2951843, B = 1700261650, arrivals 275/229. -/
theorem cell9_arrivals :
    iter 275 1700261650 = 1 ∧ iter 229 15302354849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1700261650 ↔ P 15302354849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 274, value 2. -/
theorem cell9_meet : iter 274 1700261650 = iter 274 15302354849 := by
  decide +kernel
/-- Cell 10 at j = 2882: u = 163 + 2882*2048 = 5902499, B = 3399839506, arrivals 192/165. -/
theorem cell10_arrivals :
    iter 192 3399839506 = 1 ∧ iter 165 30598555553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3399839506 ↔ P 30598555553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3399839506 ≠ iter k 30598555553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2882: u = 1187 + 2882*4096 = 11805859, B = 6800174866, arrivals 193/120. -/
theorem cell11_arrivals :
    iter 193 6800174866 = 1 ∧ iter 120 61201573793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6800174866 ↔ P 61201573793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6800174866 ≠ iter k 61201573793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2882: u = 7331 + 2882*8192 = 23616675, B = 13603204882, arrivals 140/129. -/
theorem cell12_arrivals :
    iter 140 13603204882 = 1 ∧ iter 129 122428843937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13603204882 ↔ P 122428843937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13603204882 ≠ iter k 122428843937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2882: u = 3235 + 2882*16384 = 47221923, B = 27199827730, arrivals 122/176. -/
theorem cell13_arrivals :
    iter 122 27199827730 = 1 ∧ iter 176 244798449569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27199827730 ↔ P 244798449569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27199827730 = iter 175 244798449569 := by
  decide +kernel
/-- Cell 14 at j = 2882: u = 11427 + 2882*32768 = 94448803, B = 54402510610, arrivals 123/107. -/
theorem cell14_arrivals :
    iter 123 54402510610 = 1 ∧ iter 107 489622595489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54402510610 ↔ P 489622595489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 54402510610 = iter 122 489622595489 := by
  decide +kernel
/-- Cell 16 at j = 2882: u = 27811 + 2882*131072 = 377777315, B = 217599733522, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 217599733522 = 1 ∧ iter 209 1958397601697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217599733522 ↔ P 1958397601697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 533567. -/
theorem cell16_meet : iter 128 217599733522 = iter 128 1958397601697 := by
  decide +kernel
/-- Cell 17 at j = 2882: u = 224419 + 2882*262144 = 755723427, B = 435296694034, arrivals 180/210. -/
theorem cell17_arrivals :
    iter 180 435296694034 = 1 ∧ iter 210 3917670246305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435296694034 ↔ P 3917670246305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 435296694034 = iter 209 3917670246305 := by
  decide +kernel
/-- Cell 18 at j = 2882: u = 93347 + 2882*524288 = 1511091363, B = 870388625170, arrivals 173/257. -/
theorem cell18_arrivals :
    iter 173 870388625170 = 1 ∧ iter 257 7833497626529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870388625170 ↔ P 7833497626529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 870388625170 = iter 256 7833497626529 := by
  decide +kernel
/-- Cell 28 at j = 2882: u = 409824419 + 2882*452984832 = 1305912110243, B = 752205375500050, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 752205375500050 = 1 ∧ iter 270 6769848379500449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752205375500050 ↔ P 6769848379500449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 147, value 23081483. -/
theorem cell28_meet : iter 147 752205375500050 = iter 147 6769848379500449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2882: [4, 5, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 53132050 ≠ iter k 478188449 ∧
    iter k 106243858 ≠ iter k 956194721 ∧
    iter k 3399839506 ≠ iter k 30598555553 ∧
    iter k 6800174866 ≠ iter k 61201573793 ∧
    iter k 13603204882 ≠ iter k 122428843937 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2882
