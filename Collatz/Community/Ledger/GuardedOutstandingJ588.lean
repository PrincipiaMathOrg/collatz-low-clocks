set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 588.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 588, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 588 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 588.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ588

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










/-- Cell 0 at j = 588: u = 0 + 588*2 = 1176, B = 677458, arrivals 121/94. -/
theorem cell0_arrivals :
    iter 121 677458 = 1 ∧ iter 94 6097121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677458 ↔ P 6097121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 677458 ≠ iter k 6097121 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 588: u = 1 + 588*4 = 2353, B = 1355410, arrivals 60/149. -/
theorem cell1_arrivals :
    iter 60 1355410 = 1 ∧ iter 149 12198689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1355410 ↔ P 12198689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1355410 ≠ iter k 12198689 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 588: u = 7 + 588*8 = 4711, B = 2713618, arrivals 66/112. -/
theorem cell2_arrivals :
    iter 66 2713618 = 1 ∧ iter 112 24422561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2713618 ↔ P 24422561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 2713618 = iter 111 24422561 := by
  decide +kernel
/-- Cell 3 at j = 588: u = 11 + 588*16 = 9419, B = 5425426, arrivals 124/254. -/
theorem cell3_arrivals :
    iter 124 5425426 = 1 ∧ iter 254 48828833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5425426 ↔ P 48828833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 253, value 2. -/
theorem cell3_meet : iter 253 5425426 = iter 253 48828833 := by
  decide +kernel
/-- Cell 4 at j = 588: u = 19 + 588*32 = 18835, B = 10849042, arrivals 87/87. -/
theorem cell4_arrivals :
    iter 87 10849042 = 1 ∧ iter 87 97641377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10849042 ↔ P 97641377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 229106. -/
theorem cell4_meet : iter 23 10849042 = iter 23 97641377 := by
  decide +kernel
/-- Cell 5 at j = 588: u = 3 + 588*64 = 37635, B = 21677842, arrivals 153/64. -/
theorem cell5_arrivals :
    iter 153 21677842 = 1 ∧ iter 64 195100577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21677842 ↔ P 195100577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21677842 ≠ iter k 195100577 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 588: u = 99 + 588*128 = 75363, B = 43409170, arrivals 97/135. -/
theorem cell6_arrivals :
    iter 97 43409170 = 1 ∧ iter 135 390682529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43409170 ↔ P 390682529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 43409170 = iter 134 390682529 := by
  decide +kernel
/-- Cell 7 at j = 588: u = 35 + 588*256 = 150563, B = 86724370, arrivals 66/66. -/
theorem cell7_arrivals :
    iter 66 86724370 = 1 ∧ iter 66 780519329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86724370 ↔ P 780519329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8682230. -/
theorem cell7_meet : iter 16 86724370 = iter 16 780519329 := by
  decide +kernel
/-- Cell 8 at j = 588: u = 419 + 588*512 = 301475, B = 173649682, arrivals 67/118. -/
theorem cell8_arrivals :
    iter 67 173649682 = 1 ∧ iter 118 1562847137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173649682 ↔ P 1562847137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 173649682 ≠ iter k 1562847137 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 588: u = 675 + 588*1024 = 602787, B = 347205394, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 347205394 = 1 ∧ iter 187 3124848545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347205394 ↔ P 3124848545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 1159967. -/
theorem cell9_meet : iter 32 347205394 = iter 32 3124848545 := by
  decide +kernel
/-- Cell 10 at j = 588: u = 163 + 588*2048 = 1204387, B = 693726994, arrivals 169/185. -/
theorem cell10_arrivals :
    iter 169 693726994 = 1 ∧ iter 185 6243542945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693726994 ↔ P 6243542945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 693726994 = iter 184 6243542945 := by
  decide +kernel
/-- Cell 11 at j = 588: u = 1187 + 588*4096 = 2409635, B = 1387949842, arrivals 102/159. -/
theorem cell11_arrivals :
    iter 102 1387949842 = 1 ∧ iter 159 12491548577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1387949842 ↔ P 12491548577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1387949842 ≠ iter k 12491548577 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 588: u = 7331 + 588*8192 = 4824227, B = 2778754834, arrivals 103/141. -/
theorem cell12_arrivals :
    iter 103 2778754834 = 1 ∧ iter 141 25008793505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2778754834 ↔ P 25008793505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 2778754834 = iter 140 25008793505 := by
  decide +kernel
/-- Cell 13 at j = 588: u = 3235 + 588*16384 = 9637027, B = 5550927634, arrivals 169/199. -/
theorem cell13_arrivals :
    iter 169 5550927634 = 1 ∧ iter 199 49958348705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5550927634 ↔ P 49958348705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 5550927634 = iter 198 49958348705 := by
  decide +kernel
/-- Cell 14 at j = 588: u = 11427 + 588*32768 = 19279011, B = 11104710418, arrivals 246/154. -/
theorem cell14_arrivals :
    iter 246 11104710418 = 1 ∧ iter 154 99942393761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11104710418 ↔ P 99942393761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 245, value 2. -/
theorem cell14_meet : iter 245 11104710418 = iter 245 99942393761 := by
  decide +kernel
/-- Cell 16 at j = 588: u = 27811 + 588*131072 = 77098147, B = 44408532754, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 44408532754 = 1 ∧ iter 164 399676794785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44408532754 ↔ P 399676794785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 19804061. -/
theorem cell16_meet : iter 46 44408532754 = iter 46 399676794785 := by
  decide +kernel
/-- Cell 17 at j = 588: u = 224419 + 588*262144 = 154365091, B = 88914292498, arrivals 173/249. -/
theorem cell17_arrivals :
    iter 173 88914292498 = 1 ∧ iter 249 800228632481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88914292498 ↔ P 800228632481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 248, value 2. -/
theorem cell17_meet : iter 248 88914292498 = iter 248 800228632481 := by
  decide +kernel
/-- Cell 18 at j = 588: u = 93347 + 588*524288 = 308374691, B = 177623822098, arrivals 166/177. -/
theorem cell18_arrivals :
    iter 166 177623822098 = 1 ∧ iter 177 1598614398881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177623822098 ↔ P 1598614398881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 177623822098 ≠ iter k 1598614398881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 588: u = 409824419 + 588*452984832 = 266764905635, B = 153656585645842, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 153656585645842 = 1 ∧ iter 236 1382909270812577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153656585645842 ↔ P 1382909270812577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 86724943751. -/
theorem cell28_meet : iter 52 153656585645842 = iter 52 1382909270812577 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 588: [0, 1, 5, 8, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 677458 ≠ iter k 6097121 ∧
    iter k 1355410 ≠ iter k 12198689 ∧
    iter k 21677842 ≠ iter k 195100577 ∧
    iter k 173649682 ≠ iter k 1562847137 ∧
    iter k 1387949842 ≠ iter k 12491548577 ∧
    iter k 177623822098 ≠ iter k 1598614398881 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ588
