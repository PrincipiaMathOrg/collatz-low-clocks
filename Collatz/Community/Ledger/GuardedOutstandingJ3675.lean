set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3675.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3675, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3675 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3675.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3675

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










/-- Cell 0 at j = 3675: u = 0 + 3675*2 = 7350, B = 4233682, arrivals 130/103. -/
theorem cell0_arrivals :
    iter 130 4233682 = 1 ∧ iter 103 38103137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4233682 ↔ P 38103137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4233682 ≠ iter k 38103137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3675: u = 1 + 3675*4 = 14701, B = 8467858, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 8467858 = 1 ∧ iter 131 76210721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8467858 ↔ P 76210721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 1793. -/
theorem cell1_meet : iter 55 8467858 = iter 55 76210721 := by
  decide +kernel
/-- Cell 2 at j = 3675: u = 7 + 3675*8 = 29407, B = 16938514, arrivals 178/124. -/
theorem cell2_arrivals :
    iter 178 16938514 = 1 ∧ iter 124 152446625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16938514 ↔ P 152446625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 16938514 = iter 177 152446625 := by
  decide +kernel
/-- Cell 3 at j = 3675: u = 11 + 3675*16 = 58811, B = 33875218, arrivals 103/133. -/
theorem cell3_arrivals :
    iter 103 33875218 = 1 ∧ iter 133 304876961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33875218 ↔ P 304876961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 33875218 = iter 132 304876961 := by
  decide +kernel
/-- Cell 4 at j = 3675: u = 19 + 3675*32 = 117619, B = 67748626, arrivals 107/123. -/
theorem cell4_arrivals :
    iter 107 67748626 = 1 ∧ iter 123 609737633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67748626 ↔ P 609737633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 67748626 = iter 122 609737633 := by
  decide +kernel
/-- Cell 5 at j = 3675: u = 3 + 3675*64 = 235203, B = 135477010, arrivals 135/143. -/
theorem cell5_arrivals :
    iter 135 135477010 = 1 ∧ iter 143 1219293089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135477010 ↔ P 1219293089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 135477010 = iter 142 1219293089 := by
  decide +kernel
/-- Cell 6 at j = 3675: u = 99 + 3675*128 = 470499, B = 271007506, arrivals 163/182. -/
theorem cell6_arrivals :
    iter 163 271007506 = 1 ∧ iter 182 2439067553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271007506 ↔ P 2439067553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 271007506 ≠ iter k 2439067553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3675: u = 35 + 3675*256 = 940835, B = 541921042, arrivals 156/126. -/
theorem cell7_arrivals :
    iter 156 541921042 = 1 ∧ iter 126 4877289377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541921042 ↔ P 4877289377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 541921042 = iter 155 4877289377 := by
  decide +kernel
/-- Cell 8 at j = 3675: u = 419 + 3675*512 = 1882019, B = 1084043026, arrivals 138/146. -/
theorem cell8_arrivals :
    iter 138 1084043026 = 1 ∧ iter 146 9756387233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084043026 ↔ P 9756387233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1084043026 = iter 145 9756387233 := by
  decide +kernel
/-- Cell 9 at j = 3675: u = 675 + 3675*1024 = 3763875, B = 2167992082, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2167992082 = 1 ∧ iter 139 19511928737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2167992082 ↔ P 19511928737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 1793. -/
theorem cell9_meet : iter 63 2167992082 = iter 63 19511928737 := by
  decide +kernel
/-- Cell 10 at j = 3675: u = 163 + 3675*2048 = 7526563, B = 4335300370, arrivals 170/159. -/
theorem cell10_arrivals :
    iter 170 4335300370 = 1 ∧ iter 159 39017703329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4335300370 ↔ P 39017703329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4335300370 ≠ iter k 39017703329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3675: u = 1187 + 3675*4096 = 15053987, B = 8671096594, arrivals 114/179. -/
theorem cell11_arrivals :
    iter 114 8671096594 = 1 ∧ iter 179 78039869345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8671096594 ↔ P 78039869345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8671096594 ≠ iter k 78039869345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3675: u = 7331 + 3675*8192 = 30112931, B = 17345048338, arrivals 180/310. -/
theorem cell12_arrivals :
    iter 180 17345048338 = 1 ∧ iter 310 156105435041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17345048338 ↔ P 156105435041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 309, value 2. -/
theorem cell12_meet : iter 309 17345048338 = iter 309 156105435041 := by
  decide +kernel
/-- Cell 13 at j = 3675: u = 3235 + 3675*16384 = 60214435, B = 34683514642, arrivals 151/116. -/
theorem cell13_arrivals :
    iter 151 34683514642 = 1 ∧ iter 116 312151631777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34683514642 ↔ P 312151631777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34683514642 ≠ iter k 312151631777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3675: u = 11427 + 3675*32768 = 120433827, B = 69369884434, arrivals 117/174. -/
theorem cell14_arrivals :
    iter 117 69369884434 = 1 ∧ iter 174 624328959905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69369884434 ↔ P 624328959905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69369884434 ≠ iter k 624328959905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3675: u = 27811 + 3675*131072 = 481717411, B = 277469228818, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 277469228818 = 1 ∧ iter 119 2497223059361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277469228818 ↔ P 2497223059361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 549325811. -/
theorem cell16_meet : iter 28 277469228818 = iter 28 2497223059361 := by
  decide +kernel
/-- Cell 17 at j = 3675: u = 224419 + 3675*262144 = 963603619, B = 555035684626, arrivals 136/174. -/
theorem cell17_arrivals :
    iter 136 555035684626 = 1 ∧ iter 174 4995321161633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555035684626 ↔ P 4995321161633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 555035684626 = iter 173 4995321161633 := by
  decide +kernel
/-- Cell 18 at j = 3675: u = 93347 + 3675*524288 = 1926851747, B = 1109866606354, arrivals 178/156. -/
theorem cell18_arrivals :
    iter 178 1109866606354 = 1 ∧ iter 156 9988799457185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109866606354 ↔ P 9988799457185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1109866606354 = iter 177 9988799457185 := by
  decide +kernel
/-- Cell 28 at j = 3675: u = 409824419 + 3675*452984832 = 1665129082019, B = 959114351243026, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 959114351243026 = 1 ∧ iter 207 8632029161187233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959114351243026 ↔ P 8632029161187233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 71286442535. -/
theorem cell28_meet : iter 47 959114351243026 = iter 47 8632029161187233 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3675: [0, 6, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4233682 ≠ iter k 38103137 ∧
    iter k 271007506 ≠ iter k 2439067553 ∧
    iter k 4335300370 ≠ iter k 39017703329 ∧
    iter k 8671096594 ≠ iter k 78039869345 ∧
    iter k 34683514642 ≠ iter k 312151631777 ∧
    iter k 69369884434 ≠ iter k 624328959905 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3675
