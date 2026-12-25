set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 376.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 376, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 376 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 376.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ376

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










/-- Cell 0 at j = 376: u = 0 + 376*2 = 752, B = 433234, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 433234 = 1 ∧ iter 103 3899105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433234 ↔ P 3899105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 36596. -/
theorem cell0_meet : iter 21 433234 = iter 21 3899105 := by
  decide +kernel
/-- Cell 1 at j = 376: u = 1 + 376*4 = 1505, B = 866962, arrivals 123/118. -/
theorem cell1_arrivals :
    iter 123 866962 = 1 ∧ iter 118 7802657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866962 ↔ P 7802657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 866962 ≠ iter k 7802657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 376: u = 7 + 376*8 = 3015, B = 1736722, arrivals 124/170. -/
theorem cell2_arrivals :
    iter 124 1736722 = 1 ∧ iter 170 15630497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1736722 ↔ P 15630497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 1736722 = iter 169 15630497 := by
  decide +kernel
/-- Cell 3 at j = 376: u = 11 + 376*16 = 6027, B = 3471634, arrivals 144/152. -/
theorem cell3_arrivals :
    iter 144 3471634 = 1 ∧ iter 152 31244705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3471634 ↔ P 31244705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 3471634 = iter 151 31244705 := by
  decide +kernel
/-- Cell 4 at j = 376: u = 19 + 376*32 = 12051, B = 6941458, arrivals 153/145. -/
theorem cell4_arrivals :
    iter 153 6941458 = 1 ∧ iter 145 62473121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6941458 ↔ P 62473121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 6941458 = iter 152 62473121 := by
  decide +kernel
/-- Cell 5 at j = 376: u = 3 + 376*64 = 24067, B = 13862674, arrivals 146/54. -/
theorem cell5_arrivals :
    iter 146 13862674 = 1 ∧ iter 54 124764065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13862674 ↔ P 124764065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 13862674 = iter 145 124764065 := by
  decide +kernel
/-- Cell 6 at j = 376: u = 99 + 376*128 = 48227, B = 27778834, arrivals 74/109. -/
theorem cell6_arrivals :
    iter 74 27778834 = 1 ∧ iter 109 250009505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27778834 ↔ P 250009505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 27778834 ≠ iter k 250009505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 376: u = 35 + 376*256 = 96291, B = 55463698, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 55463698 = 1 ∧ iter 124 499173281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55463698 ↔ P 499173281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5552633. -/
theorem cell7_meet : iter 16 55463698 = iter 16 499173281 := by
  decide +kernel
/-- Cell 8 at j = 376: u = 419 + 376*512 = 192931, B = 111128338, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 111128338 = 1 ∧ iter 149 1000155041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111128338 ↔ P 1000155041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 8344037. -/
theorem cell8_meet : iter 18 111128338 = iter 18 1000155041 := by
  decide +kernel
/-- Cell 9 at j = 376: u = 675 + 376*1024 = 385699, B = 222162706, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 222162706 = 1 ∧ iter 112 1999464353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222162706 ↔ P 1999464353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 49538. -/
theorem cell9_meet : iter 47 222162706 = iter 47 1999464353 := by
  decide +kernel
/-- Cell 10 at j = 376: u = 163 + 376*2048 = 770211, B = 443641618, arrivals 132/181. -/
theorem cell10_arrivals :
    iter 132 443641618 = 1 ∧ iter 181 3992774561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443641618 ↔ P 3992774561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 443641618 ≠ iter k 3992774561 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 376: u = 1187 + 376*4096 = 1541283, B = 887779090, arrivals 128/152. -/
theorem cell11_arrivals :
    iter 128 887779090 = 1 ∧ iter 152 7990011809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887779090 ↔ P 7990011809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 887779090 = iter 151 7990011809 := by
  decide +kernel
/-- Cell 12 at j = 376: u = 7331 + 376*8192 = 3087523, B = 1778413330, arrivals 134/142. -/
theorem cell12_arrivals :
    iter 134 1778413330 = 1 ∧ iter 142 16005719969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1778413330 ↔ P 16005719969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 1778413330 = iter 141 16005719969 := by
  decide +kernel
/-- Cell 13 at j = 376: u = 3235 + 376*16384 = 6163619, B = 3550244626, arrivals 154/116. -/
theorem cell13_arrivals :
    iter 154 3550244626 = 1 ∧ iter 116 31952201633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3550244626 ↔ P 31952201633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 3550244626 = iter 153 31952201633 := by
  decide +kernel
/-- Cell 14 at j = 376: u = 11427 + 376*32768 = 12332195, B = 7103344402, arrivals 117/220. -/
theorem cell14_arrivals :
    iter 117 7103344402 = 1 ∧ iter 220 63930099617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7103344402 ↔ P 63930099617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7103344402 ≠ iter k 63930099617 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 376: u = 27811 + 376*131072 = 49310883, B = 28403068690, arrivals 100/165. -/
theorem cell16_arrivals :
    iter 100 28403068690 = 1 ∧ iter 165 255627618209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28403068690 ↔ P 255627618209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 28403068690 ≠ iter k 255627618209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 376: u = 224419 + 376*262144 = 98790563, B = 56903364370, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 56903364370 = 1 ∧ iter 185 512130279329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56903364370 ↔ P 512130279329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 114581. -/
theorem cell17_meet : iter 95 56903364370 = iter 95 512130279329 := by
  decide +kernel
/-- Cell 18 at j = 376: u = 93347 + 376*524288 = 197225635, B = 113601965842, arrivals 151/102. -/
theorem cell18_arrivals :
    iter 151 113601965842 = 1 ∧ iter 102 1022417692577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113601965842 ↔ P 1022417692577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 113601965842 ≠ iter k 1022417692577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 376: u = 409824419 + 376*452984832 = 170732121251, B = 98341701840658, arrivals 229/145. -/
theorem cell28_arrivals :
    iter 229 98341701840658 = 1 ∧ iter 145 885075316565921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98341701840658 ↔ P 885075316565921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 98341701840658 = iter 228 885075316565921 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 376: [1, 6, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 866962 ≠ iter k 7802657 ∧
    iter k 27778834 ≠ iter k 250009505 ∧
    iter k 443641618 ≠ iter k 3992774561 ∧
    iter k 7103344402 ≠ iter k 63930099617 ∧
    iter k 28403068690 ≠ iter k 255627618209 ∧
    iter k 113601965842 ≠ iter k 1022417692577 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ376
