set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2066.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2066, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2066 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2066.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2066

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










/-- Cell 0 at j = 2066: u = 0 + 2066*2 = 4132, B = 2380114, arrivals 115/115. -/
theorem cell0_arrivals :
    iter 115 2380114 = 1 ∧ iter 115 21421025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2380114 ↔ P 21421025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 90578. -/
theorem cell0_meet : iter 38 2380114 = iter 38 21421025 := by
  decide +kernel
/-- Cell 1 at j = 2066: u = 1 + 2066*4 = 8265, B = 4760722, arrivals 100/116. -/
theorem cell1_arrivals :
    iter 100 4760722 = 1 ∧ iter 116 42846497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4760722 ↔ P 42846497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4760722 = iter 115 42846497 := by
  decide +kernel
/-- Cell 2 at j = 2066: u = 7 + 2066*8 = 16535, B = 9524242, arrivals 98/117. -/
theorem cell2_arrivals :
    iter 98 9524242 = 1 ∧ iter 117 85718177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9524242 ↔ P 85718177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9524242 ≠ iter k 85718177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2066: u = 11 + 2066*16 = 33067, B = 19046674, arrivals 175/118. -/
theorem cell3_arrivals :
    iter 175 19046674 = 1 ∧ iter 118 171420065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19046674 ↔ P 171420065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19046674 ≠ iter k 171420065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2066: u = 19 + 2066*32 = 66131, B = 38091538, arrivals 130/176. -/
theorem cell4_arrivals :
    iter 130 38091538 = 1 ∧ iter 176 342823841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38091538 ↔ P 342823841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 175, value 2. -/
theorem cell4_meet : iter 175 38091538 = iter 175 342823841 := by
  decide +kernel
/-- Cell 5 at j = 2066: u = 3 + 2066*64 = 132227, B = 76162834, arrivals 177/74. -/
theorem cell5_arrivals :
    iter 177 76162834 = 1 ∧ iter 74 685465505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76162834 ↔ P 685465505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76162834 ≠ iter k 685465505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2066: u = 99 + 2066*128 = 264547, B = 152379154, arrivals 159/216. -/
theorem cell6_arrivals :
    iter 159 152379154 = 1 ∧ iter 216 1371412385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152379154 ↔ P 1371412385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 152379154 ≠ iter k 1371412385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2066: u = 35 + 2066*256 = 528931, B = 304664338, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 304664338 = 1 ∧ iter 122 2741979041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304664338 ↔ P 2741979041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 18137. -/
theorem cell7_meet : iter 60 304664338 = iter 60 2741979041 := by
  decide +kernel
/-- Cell 8 at j = 2066: u = 419 + 2066*512 = 1058211, B = 609529618, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 609529618 = 1 ∧ iter 180 5485766561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609529618 ↔ P 5485766561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 102974267. -/
theorem cell8_meet : iter 20 609529618 = iter 20 5485766561 := by
  decide +kernel
/-- Cell 9 at j = 2066: u = 675 + 2066*1024 = 2116259, B = 1218965266, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1218965266 = 1 ∧ iter 162 10970687393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218965266 ↔ P 10970687393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 2899199. -/
theorem cell9_meet : iter 42 1218965266 = iter 42 10970687393 := by
  decide +kernel
/-- Cell 10 at j = 2066: u = 163 + 2066*2048 = 4231331, B = 2437246738, arrivals 125/125. -/
theorem cell10_arrivals :
    iter 125 2437246738 = 1 ∧ iter 125 21935220641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2437246738 ↔ P 21935220641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 692. -/
theorem cell10_meet : iter 101 2437246738 = iter 101 21935220641 := by
  decide +kernel
/-- Cell 11 at j = 2066: u = 1187 + 2066*4096 = 8463523, B = 4874989330, arrivals 164/126. -/
theorem cell11_arrivals :
    iter 164 4874989330 = 1 ∧ iter 126 43874903969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4874989330 ↔ P 43874903969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 4874989330 = iter 163 43874903969 := by
  decide +kernel
/-- Cell 12 at j = 2066: u = 7331 + 2066*8192 = 16932003, B = 9752833810, arrivals 184/184. -/
theorem cell12_arrivals :
    iter 184 9752833810 = 1 ∧ iter 184 87775504289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9752833810 ↔ P 87775504289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 47. -/
theorem cell12_meet : iter 118 9752833810 = iter 118 87775504289 := by
  decide +kernel
/-- Cell 13 at j = 2066: u = 3235 + 2066*16384 = 33852579, B = 19499085586, arrivals 166/128. -/
theorem cell13_arrivals :
    iter 166 19499085586 = 1 ∧ iter 128 175491770273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19499085586 ↔ P 175491770273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 19499085586 = iter 165 175491770273 := by
  decide +kernel
/-- Cell 14 at j = 2066: u = 11427 + 2066*32768 = 67710115, B = 39001026322, arrivals 167/167. -/
theorem cell14_arrivals :
    iter 167 39001026322 = 1 ∧ iter 167 351009236897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39001026322 ↔ P 351009236897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 148, value 200. -/
theorem cell14_meet : iter 148 39001026322 = iter 148 351009236897 := by
  decide +kernel
/-- Cell 16 at j = 2066: u = 27811 + 2066*131072 = 270822563, B = 155993796370, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 155993796370 = 1 ∧ iter 131 1403944167329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155993796370 ↔ P 1403944167329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 260577128. -/
theorem cell16_meet : iter 33 155993796370 = iter 33 1403944167329 := by
  decide +kernel
/-- Cell 17 at j = 2066: u = 224419 + 2066*262144 = 541813923, B = 312084819730, arrivals 132/170. -/
theorem cell17_arrivals :
    iter 132 312084819730 = 1 ∧ iter 170 2808763377569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312084819730 ↔ P 2808763377569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 312084819730 = iter 169 2808763377569 := by
  decide +kernel
/-- Cell 18 at j = 2066: u = 93347 + 2066*524288 = 1083272355, B = 623964876562, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 623964876562 = 1 ∧ iter 171 5615683889057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623964876562 ↔ P 5615683889057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 278258186. -/
theorem cell18_meet : iter 46 623964876562 = iter 46 5615683889057 := by
  decide +kernel
/-- Cell 28 at j = 2066: u = 409824419 + 2066*452984832 = 936276487331, B = 539295256702738, arrivals 195/287. -/
theorem cell28_arrivals :
    iter 195 539295256702738 = 1 ∧ iter 287 4853657310324641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539295256702738 ↔ P 4853657310324641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 539295256702738 = iter 286 4853657310324641 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2066: [2, 3, 5, 6]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9524242 ≠ iter k 85718177 ∧
    iter k 19046674 ≠ iter k 171420065 ∧
    iter k 76162834 ≠ iter k 685465505 ∧
    iter k 152379154 ≠ iter k 1371412385 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k⟩

end GuardedOutstandingJ2066
