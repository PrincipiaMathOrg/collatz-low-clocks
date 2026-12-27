set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1191.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1191, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1191 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1191.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1191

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










/-- Cell 0 at j = 1191: u = 0 + 1191*2 = 2382, B = 1372114, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 1372114 = 1 ∧ iter 95 12349025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1372114 ↔ P 12349025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 92828. -/
theorem cell0_meet : iter 34 1372114 = iter 34 12349025 := by
  decide +kernel
/-- Cell 1 at j = 1191: u = 1 + 1191*4 = 4765, B = 2744722, arrivals 42/74. -/
theorem cell1_arrivals :
    iter 42 2744722 = 1 ∧ iter 74 24702497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2744722 ↔ P 24702497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 2744722 = iter 73 24702497 := by
  decide +kernel
/-- Cell 2 at j = 1191: u = 7 + 1191*8 = 9535, B = 5492242, arrivals 151/170. -/
theorem cell2_arrivals :
    iter 151 5492242 = 1 ∧ iter 170 49430177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5492242 ↔ P 49430177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5492242 ≠ iter k 49430177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1191: u = 11 + 1191*16 = 19067, B = 10982674, arrivals 95/133. -/
theorem cell3_arrivals :
    iter 95 10982674 = 1 ∧ iter 133 98844065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10982674 ↔ P 98844065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 10982674 = iter 132 98844065 := by
  decide +kernel
/-- Cell 4 at j = 1191: u = 19 + 1191*32 = 38131, B = 21963538, arrivals 134/172. -/
theorem cell4_arrivals :
    iter 134 21963538 = 1 ∧ iter 172 197671841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21963538 ↔ P 197671841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 21963538 = iter 171 197671841 := by
  decide +kernel
/-- Cell 5 at j = 1191: u = 3 + 1191*64 = 76227, B = 43906834, arrivals 143/173. -/
theorem cell5_arrivals :
    iter 143 43906834 = 1 ∧ iter 173 395161505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43906834 ↔ P 395161505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 43906834 = iter 172 395161505 := by
  decide +kernel
/-- Cell 6 at j = 1191: u = 99 + 1191*128 = 152547, B = 87867154, arrivals 155/136. -/
theorem cell6_arrivals :
    iter 155 87867154 = 1 ∧ iter 136 790804385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87867154 ↔ P 790804385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 87867154 ≠ iter k 790804385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1191: u = 35 + 1191*256 = 304931, B = 175640338, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 175640338 = 1 ∧ iter 102 1580763041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175640338 ↔ P 1580763041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 141149. -/
theorem cell7_meet : iter 61 175640338 = iter 61 1580763041 := by
  decide +kernel
/-- Cell 8 at j = 1191: u = 419 + 1191*512 = 610211, B = 351481618, arrivals 222/146. -/
theorem cell8_arrivals :
    iter 222 351481618 = 1 ∧ iter 146 3163334561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351481618 ↔ P 3163334561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 221, value 2. -/
theorem cell8_meet : iter 221 351481618 = iter 221 3163334561 := by
  decide +kernel
/-- Cell 9 at j = 1191: u = 675 + 1191*1024 = 1220259, B = 702869266, arrivals 158/120. -/
theorem cell9_arrivals :
    iter 158 702869266 = 1 ∧ iter 120 6325823393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702869266 ↔ P 6325823393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 702869266 = iter 157 6325823393 := by
  decide +kernel
/-- Cell 10 at j = 1191: u = 163 + 1191*2048 = 2439331, B = 1405054738, arrivals 83/148. -/
theorem cell10_arrivals :
    iter 83 1405054738 = 1 ∧ iter 148 12645492641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1405054738 ↔ P 12645492641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1405054738 ≠ iter k 12645492641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1191: u = 1187 + 1191*4096 = 4879523, B = 2810605330, arrivals 122/103. -/
theorem cell11_arrivals :
    iter 122 2810605330 = 1 ∧ iter 103 25295447969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2810605330 ↔ P 25295447969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2810605330 ≠ iter k 25295447969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1191: u = 7331 + 1191*8192 = 9764003, B = 5624065810, arrivals 180/169. -/
theorem cell12_arrivals :
    iter 180 5624065810 = 1 ∧ iter 169 50616592289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5624065810 ↔ P 50616592289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5624065810 ≠ iter k 50616592289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1191: u = 3235 + 1191*16384 = 19516579, B = 11241549586, arrivals 124/254. -/
theorem cell13_arrivals :
    iter 124 11241549586 = 1 ∧ iter 254 101173946273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11241549586 ↔ P 101173946273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 253, value 2. -/
theorem cell13_meet : iter 253 11241549586 = iter 253 101173946273 := by
  decide +kernel
/-- Cell 14 at j = 1191: u = 11427 + 1191*32768 = 39038115, B = 22485954322, arrivals 109/247. -/
theorem cell14_arrivals :
    iter 109 22485954322 = 1 ∧ iter 247 202373588897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22485954322 ↔ P 202373588897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 22485954322 = iter 246 202373588897 := by
  decide +kernel
/-- Cell 16 at j = 1191: u = 27811 + 1191*131072 = 156134563, B = 89933508370, arrivals 73/73. -/
theorem cell16_arrivals :
    iter 73 89933508370 = 1 ∧ iter 73 809401575329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89933508370 ↔ P 809401575329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 133535882. -/
theorem cell16_meet : iter 30 89933508370 = iter 30 809401575329 := by
  decide +kernel
/-- Cell 17 at j = 1191: u = 224419 + 1191*262144 = 312437923, B = 179964243730, arrivals 109/155. -/
theorem cell17_arrivals :
    iter 109 179964243730 = 1 ∧ iter 155 1619678193569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179964243730 ↔ P 1619678193569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 179964243730 = iter 154 1619678193569 := by
  decide +kernel
/-- Cell 18 at j = 1191: u = 93347 + 1191*524288 = 624520355, B = 359723724562, arrivals 113/129. -/
theorem cell18_arrivals :
    iter 113 359723724562 = 1 ∧ iter 129 3237513521057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359723724562 ↔ P 3237513521057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 2. -/
theorem cell18_meet : iter 128 359723724562 = iter 128 3237513521057 := by
  decide +kernel
/-- Cell 28 at j = 1191: u = 409824419 + 1191*452984832 = 539914759331, B = 310990901374738, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 310990901374738 = 1 ∧ iter 191 2798918112372641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310990901374738 ↔ P 2798918112372641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 54235748. -/
theorem cell28_meet : iter 70 310990901374738 = iter 70 2798918112372641 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1191: [2, 6, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5492242 ≠ iter k 49430177 ∧
    iter k 87867154 ≠ iter k 790804385 ∧
    iter k 1405054738 ≠ iter k 12645492641 ∧
    iter k 2810605330 ≠ iter k 25295447969 ∧
    iter k 5624065810 ≠ iter k 50616592289 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1191
