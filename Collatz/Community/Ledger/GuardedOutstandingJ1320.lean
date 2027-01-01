set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1320.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1320, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1320 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1320.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1320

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










/-- Cell 0 at j = 1320: u = 0 + 1320*2 = 2640, B = 1520722, arrivals 62/146. -/
theorem cell0_arrivals :
    iter 62 1520722 = 1 ∧ iter 146 13686497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1520722 ↔ P 13686497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1520722 = iter 145 13686497 := by
  decide +kernel
/-- Cell 1 at j = 1320: u = 1 + 1320*4 = 5281, B = 3041938, arrivals 58/120. -/
theorem cell1_arrivals :
    iter 58 3041938 = 1 ∧ iter 120 27377441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3041938 ↔ P 27377441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 3041938 = iter 119 27377441 := by
  decide +kernel
/-- Cell 2 at j = 1320: u = 7 + 1320*8 = 10567, B = 6086674, arrivals 148/113. -/
theorem cell2_arrivals :
    iter 148 6086674 = 1 ∧ iter 113 54780065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6086674 ↔ P 54780065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6086674 ≠ iter k 54780065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1320: u = 11 + 1320*16 = 21131, B = 12171538, arrivals 92/176. -/
theorem cell3_arrivals :
    iter 92 12171538 = 1 ∧ iter 176 109543841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12171538 ↔ P 109543841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 12171538 = iter 175 109543841 := by
  decide +kernel
/-- Cell 4 at j = 1320: u = 19 + 1320*32 = 42259, B = 24341266, arrivals 188/61. -/
theorem cell4_arrivals :
    iter 188 24341266 = 1 ∧ iter 61 219071393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24341266 ↔ P 219071393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24341266 ≠ iter k 219071393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1320: u = 3 + 1320*64 = 84483, B = 48662290, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 48662290 = 1 ∧ iter 132 437960609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48662290 ↔ P 437960609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 8363. -/
theorem cell5_meet : iter 87 48662290 = iter 87 437960609 := by
  decide +kernel
/-- Cell 6 at j = 1320: u = 99 + 1320*128 = 169059, B = 97378066, arrivals 98/152. -/
theorem cell6_arrivals :
    iter 98 97378066 = 1 ∧ iter 152 876402593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97378066 ↔ P 876402593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 97378066 = iter 151 876402593 := by
  decide +kernel
/-- Cell 7 at j = 1320: u = 35 + 1320*256 = 337955, B = 194662162, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 194662162 = 1 ∧ iter 164 1751959457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194662162 ↔ P 1751959457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19488197. -/
theorem cell7_meet : iter 16 194662162 = iter 16 1751959457 := by
  decide +kernel
/-- Cell 8 at j = 1320: u = 419 + 1320*512 = 676259, B = 389525266, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 389525266 = 1 ∧ iter 154 3505727393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389525266 ↔ P 3505727393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 29247383. -/
theorem cell8_meet : iter 18 389525266 = iter 18 3505727393 := by
  decide +kernel
/-- Cell 9 at j = 1320: u = 675 + 1320*1024 = 1352355, B = 778956562, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 778956562 = 1 ∧ iter 117 7010609057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778956562 ↔ P 7010609057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 37011755. -/
theorem cell9_meet : iter 25 778956562 = iter 25 7010609057 := by
  decide +kernel
/-- Cell 10 at j = 1320: u = 163 + 1320*2048 = 2703523, B = 1557229330, arrivals 156/118. -/
theorem cell10_arrivals :
    iter 156 1557229330 = 1 ∧ iter 118 14015063969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1557229330 ↔ P 14015063969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1557229330 = iter 155 14015063969 := by
  decide +kernel
/-- Cell 11 at j = 1320: u = 1187 + 1320*4096 = 5407907, B = 3114954514, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 3114954514 = 1 ∧ iter 130 28034590625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3114954514 ↔ P 28034590625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 12333800. -/
theorem cell11_meet : iter 27 3114954514 = iter 27 28034590625 := by
  decide +kernel
/-- Cell 12 at j = 1320: u = 7331 + 1320*8192 = 10820771, B = 6232764178, arrivals 101/177. -/
theorem cell12_arrivals :
    iter 101 6232764178 = 1 ∧ iter 177 56094877601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6232764178 ↔ P 56094877601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 6232764178 = iter 176 56094877601 := by
  decide +kernel
/-- Cell 13 at j = 1320: u = 3235 + 1320*16384 = 21630115, B = 12458946322, arrivals 170/186. -/
theorem cell13_arrivals :
    iter 170 12458946322 = 1 ∧ iter 186 112130516897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12458946322 ↔ P 112130516897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 12458946322 = iter 185 112130516897 := by
  decide +kernel
/-- Cell 14 at j = 1320: u = 11427 + 1320*32768 = 43265187, B = 24920747794, arrivals 160/263. -/
theorem cell14_arrivals :
    iter 160 24920747794 = 1 ∧ iter 263 224286730145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24920747794 ↔ P 224286730145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24920747794 ≠ iter k 224286730145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1320: u = 27811 + 1320*131072 = 173042851, B = 99672682258, arrivals 108/246. -/
theorem cell16_arrivals :
    iter 108 99672682258 = 1 ∧ iter 246 897054140321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99672682258 ↔ P 897054140321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 99672682258 = iter 245 897054140321 := by
  decide +kernel
/-- Cell 17 at j = 1320: u = 224419 + 1320*262144 = 346254499, B = 199442591506, arrivals 128/158. -/
theorem cell17_arrivals :
    iter 128 199442591506 = 1 ∧ iter 158 1794983323553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199442591506 ↔ P 1794983323553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 199442591506 = iter 157 1794983323553 := by
  decide +kernel
/-- Cell 18 at j = 1320: u = 93347 + 1320*524288 = 692153507, B = 398680420114, arrivals 110/156. -/
theorem cell18_arrivals :
    iter 110 398680420114 = 1 ∧ iter 156 3588123781025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398680420114 ↔ P 3588123781025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 398680420114 = iter 155 3588123781025 := by
  decide +kernel
/-- Cell 28 at j = 1320: u = 409824419 + 1320*452984832 = 598349802659, B = 344649486331666, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 344649486331666 = 1 ∧ iter 150 3101845376984993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344649486331666 ↔ P 3101845376984993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 161919491231. -/
theorem cell28_meet : iter 38 344649486331666 = iter 38 3101845376984993 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1320: [2, 4, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6086674 ≠ iter k 54780065 ∧
    iter k 24341266 ≠ iter k 219071393 ∧
    iter k 24920747794 ≠ iter k 224286730145 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1320
