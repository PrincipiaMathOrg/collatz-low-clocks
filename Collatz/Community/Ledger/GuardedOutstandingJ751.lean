set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 751.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 751, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 751 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 751.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ751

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










/-- Cell 0 at j = 751: u = 0 + 751*2 = 1502, B = 865234, arrivals 104/207. -/
theorem cell0_arrivals :
    iter 104 865234 = 1 ∧ iter 207 7787105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865234 ↔ P 7787105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 865234 ≠ iter k 7787105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 751: u = 1 + 751*4 = 3005, B = 1730962, arrivals 51/105. -/
theorem cell1_arrivals :
    iter 51 1730962 = 1 ∧ iter 105 15578657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1730962 ↔ P 15578657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 1730962 = iter 104 15578657 := by
  decide +kernel
/-- Cell 2 at j = 751: u = 7 + 751*8 = 6015, B = 3464722, arrivals 106/117. -/
theorem cell2_arrivals :
    iter 106 3464722 = 1 ∧ iter 117 31182497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3464722 ↔ P 31182497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3464722 ≠ iter k 31182497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 751: u = 11 + 751*16 = 12027, B = 6927634, arrivals 145/72. -/
theorem cell3_arrivals :
    iter 145 6927634 = 1 ∧ iter 72 62348705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6927634 ↔ P 62348705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6927634 ≠ iter k 62348705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 751: u = 19 + 751*32 = 24051, B = 13853458, arrivals 111/81. -/
theorem cell4_arrivals :
    iter 111 13853458 = 1 ∧ iter 81 124681121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13853458 ↔ P 124681121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 13853458 = iter 110 124681121 := by
  decide +kernel
/-- Cell 5 at j = 751: u = 3 + 751*64 = 48067, B = 27686674, arrivals 71/223. -/
theorem cell5_arrivals :
    iter 71 27686674 = 1 ∧ iter 223 249180065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27686674 ↔ P 249180065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 222, value 2. -/
theorem cell5_meet : iter 222 27686674 = iter 222 249180065 := by
  decide +kernel
/-- Cell 6 at j = 751: u = 99 + 751*128 = 96227, B = 55426834, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 55426834 = 1 ∧ iter 156 498841505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55426834 ↔ P 498841505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 624962. -/
theorem cell6_meet : iter 35 55426834 = iter 35 498841505 := by
  decide +kernel
/-- Cell 7 at j = 751: u = 35 + 751*256 = 192291, B = 110759698, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 110759698 = 1 ∧ iter 130 996837281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110759698 ↔ P 996837281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 24949073. -/
theorem cell7_meet : iter 18 110759698 = iter 18 996837281 := by
  decide +kernel
/-- Cell 8 at j = 751: u = 419 + 751*512 = 384931, B = 221720338, arrivals 131/112. -/
theorem cell8_arrivals :
    iter 131 221720338 = 1 ∧ iter 112 1995483041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221720338 ↔ P 1995483041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 221720338 ≠ iter k 1995483041 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 751: u = 675 + 751*1024 = 769699, B = 443346706, arrivals 143/127. -/
theorem cell9_arrivals :
    iter 143 443346706 = 1 ∧ iter 127 3990120353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443346706 ↔ P 3990120353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 443346706 = iter 142 3990120353 := by
  decide +kernel
/-- Cell 10 at j = 751: u = 163 + 751*2048 = 1538211, B = 886009618, arrivals 87/198. -/
theorem cell10_arrivals :
    iter 87 886009618 = 1 ∧ iter 198 7974086561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886009618 ↔ P 7974086561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 886009618 ≠ iter k 7974086561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 751: u = 1187 + 751*4096 = 3077283, B = 1772515090, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 1772515090 = 1 ∧ iter 145 15952635809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1772515090 ↔ P 15952635809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 1711244. -/
theorem cell11_meet : iter 75 1772515090 = iter 75 15952635809 := by
  decide +kernel
/-- Cell 12 at j = 751: u = 7331 + 751*8192 = 6159523, B = 3547885330, arrivals 154/146. -/
theorem cell12_arrivals :
    iter 154 3547885330 = 1 ∧ iter 146 31930967969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3547885330 ↔ P 31930967969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 3547885330 = iter 153 31930967969 := by
  decide +kernel
/-- Cell 13 at j = 751: u = 3235 + 751*16384 = 12307619, B = 7089188626, arrivals 147/193. -/
theorem cell13_arrivals :
    iter 147 7089188626 = 1 ∧ iter 193 63802697633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7089188626 ↔ P 63802697633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 7089188626 = iter 192 63802697633 := by
  decide +kernel
/-- Cell 14 at j = 751: u = 11427 + 751*32768 = 24620195, B = 14181232402, arrivals 118/148. -/
theorem cell14_arrivals :
    iter 118 14181232402 = 1 ∧ iter 148 127631091617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14181232402 ↔ P 127631091617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 2. -/
theorem cell14_meet : iter 147 14181232402 = iter 147 127631091617 := by
  decide +kernel
/-- Cell 16 at j = 751: u = 27811 + 751*131072 = 98462883, B = 56714620690, arrivals 131/120. -/
theorem cell16_arrivals :
    iter 131 56714620690 = 1 ∧ iter 120 510431586209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56714620690 ↔ P 510431586209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 56714620690 ≠ iter k 510431586209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 751: u = 224419 + 751*262144 = 197094563, B = 113526468370, arrivals 121/135. -/
theorem cell17_arrivals :
    iter 121 113526468370 = 1 ∧ iter 135 1021738215329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113526468370 ↔ P 1021738215329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 134, value 2. -/
theorem cell17_meet : iter 134 113526468370 = iter 134 1021738215329 := by
  decide +kernel
/-- Cell 18 at j = 751: u = 93347 + 751*524288 = 393833635, B = 226848173842, arrivals 309/309. -/
theorem cell18_arrivals :
    iter 309 226848173842 = 1 ∧ iter 309 2041633564577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226848173842 ↔ P 2041633564577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 41063726. -/
theorem cell18_meet : iter 79 226848173842 = iter 79 2041633564577 := by
  decide +kernel
/-- Cell 28 at j = 751: u = 409824419 + 751*452984832 = 340601433251, B = 196186425552658, arrivals 225/249. -/
theorem cell28_arrivals :
    iter 225 196186425552658 = 1 ∧ iter 249 1765677829973921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196186425552658 ↔ P 1765677829973921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 196186425552658 = iter 248 1765677829973921 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 751: [0, 2, 3, 8, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 865234 ≠ iter k 7787105 ∧
    iter k 3464722 ≠ iter k 31182497 ∧
    iter k 6927634 ≠ iter k 62348705 ∧
    iter k 221720338 ≠ iter k 1995483041 ∧
    iter k 886009618 ≠ iter k 7974086561 ∧
    iter k 56714620690 ≠ iter k 510431586209 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ751
