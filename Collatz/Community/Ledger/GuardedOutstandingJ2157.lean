set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2157.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2157, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2157 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2157.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2157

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










/-- Cell 0 at j = 2157: u = 0 + 2157*2 = 4314, B = 2484946, arrivals 123/134. -/
theorem cell0_arrivals :
    iter 123 2484946 = 1 ∧ iter 134 22364513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2484946 ↔ P 22364513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2484946 ≠ iter k 22364513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2157: u = 1 + 2157*4 = 8629, B = 4970386, arrivals 135/97. -/
theorem cell1_arrivals :
    iter 135 4970386 = 1 ∧ iter 97 44733473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4970386 ↔ P 44733473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4970386 = iter 134 44733473 := by
  decide +kernel
/-- Cell 2 at j = 2157: u = 7 + 2157*8 = 17263, B = 9943570, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 9943570 = 1 ∧ iter 79 89492129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9943570 ↔ P 89492129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 4736. -/
theorem cell2_meet : iter 57 9943570 = iter 57 89492129 := by
  decide +kernel
/-- Cell 3 at j = 2157: u = 11 + 2157*16 = 34523, B = 19885330, arrivals 156/118. -/
theorem cell3_arrivals :
    iter 156 19885330 = 1 ∧ iter 118 178967969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19885330 ↔ P 178967969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 19885330 = iter 155 178967969 := by
  decide +kernel
/-- Cell 4 at j = 2157: u = 19 + 2157*32 = 69043, B = 39768850, arrivals 81/119. -/
theorem cell4_arrivals :
    iter 81 39768850 = 1 ∧ iter 119 357919649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39768850 ↔ P 357919649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 39768850 = iter 118 357919649 := by
  decide +kernel
/-- Cell 5 at j = 2157: u = 3 + 2157*64 = 138051, B = 79517458, arrivals 158/128. -/
theorem cell5_arrivals :
    iter 158 79517458 = 1 ∧ iter 128 715657121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79517458 ↔ P 715657121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 79517458 = iter 157 715657121 := by
  decide +kernel
/-- Cell 6 at j = 2157: u = 99 + 2157*128 = 276195, B = 159088402, arrivals 140/159. -/
theorem cell6_arrivals :
    iter 140 159088402 = 1 ∧ iter 159 1431795617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159088402 ↔ P 1431795617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 159088402 ≠ iter k 1431795617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2157: u = 35 + 2157*256 = 552227, B = 318082834, arrivals 130/103. -/
theorem cell7_arrivals :
    iter 130 318082834 = 1 ∧ iter 103 2862745505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318082834 ↔ P 2862745505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 318082834 ≠ iter k 2862745505 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2157: u = 419 + 2157*512 = 1104803, B = 636366610, arrivals 85/180. -/
theorem cell8_arrivals :
    iter 85 636366610 = 1 ∧ iter 180 5727299489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636366610 ↔ P 5727299489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 636366610 ≠ iter k 5727299489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2157: u = 675 + 2157*1024 = 2209443, B = 1272639250, arrivals 105/124. -/
theorem cell9_arrivals :
    iter 105 1272639250 = 1 ∧ iter 124 11453753249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1272639250 ↔ P 11453753249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1272639250 ≠ iter k 11453753249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2157: u = 163 + 2157*2048 = 4417699, B = 2544594706, arrivals 106/133. -/
theorem cell10_arrivals :
    iter 106 2544594706 = 1 ∧ iter 133 22901352353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2544594706 ↔ P 22901352353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2544594706 ≠ iter k 22901352353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2157: u = 1187 + 2157*4096 = 8836259, B = 5089685266, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 5089685266 = 1 ∧ iter 172 45807167393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5089685266 ↔ P 45807167393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 129123767. -/
theorem cell11_meet : iter 37 5089685266 = iter 37 45807167393 := by
  decide +kernel
/-- Cell 12 at j = 2157: u = 7331 + 2157*8192 = 17677475, B = 10182225682, arrivals 173/187. -/
theorem cell12_arrivals :
    iter 173 10182225682 = 1 ∧ iter 187 91640031137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10182225682 ↔ P 91640031137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 10182225682 = iter 186 91640031137 := by
  decide +kernel
/-- Cell 13 at j = 2157: u = 3235 + 2157*16384 = 35343523, B = 20357869330, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 20357869330 = 1 ∧ iter 136 183220823969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20357869330 ↔ P 183220823969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 35948. -/
theorem cell13_meet : iter 73 20357869330 = iter 73 183220823969 := by
  decide +kernel
/-- Cell 14 at j = 2157: u = 11427 + 2157*32768 = 70692003, B = 40718593810, arrivals 167/189. -/
theorem cell14_arrivals :
    iter 167 40718593810 = 1 ∧ iter 189 366467344289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40718593810 ↔ P 366467344289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 40718593810 = iter 188 366467344289 := by
  decide +kernel
/-- Cell 16 at j = 2157: u = 27811 + 2157*131072 = 282750115, B = 162864066322, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 162864066322 = 1 ∧ iter 139 1465776596897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162864066322 ↔ P 1465776596897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 82, value 15167. -/
theorem cell16_meet : iter 82 162864066322 = iter 82 1465776596897 := by
  decide +kernel
/-- Cell 17 at j = 2157: u = 224419 + 2157*262144 = 565669027, B = 325825359634, arrivals 170/262. -/
theorem cell17_arrivals :
    iter 170 325825359634 = 1 ∧ iter 262 2932428236705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325825359634 ↔ P 2932428236705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 325825359634 = iter 261 2932428236705 := by
  decide +kernel
/-- Cell 18 at j = 2157: u = 93347 + 2157*524288 = 1130982563, B = 651445956370, arrivals 160/141. -/
theorem cell18_arrivals :
    iter 160 651445956370 = 1 ∧ iter 141 5863013607329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651445956370 ↔ P 5863013607329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 651445956370 ≠ iter k 5863013607329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2157: u = 409824419 + 2157*452984832 = 977498107043, B = 563038909656850, arrivals 222/195. -/
theorem cell28_arrivals :
    iter 222 563038909656850 = 1 ∧ iter 195 5067350186911649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563038909656850 ↔ P 5067350186911649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 563038909656850 ≠ iter k 5067350186911649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2157: [0, 6, 7, 8, 9, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2484946 ≠ iter k 22364513 ∧
    iter k 159088402 ≠ iter k 1431795617 ∧
    iter k 318082834 ≠ iter k 2862745505 ∧
    iter k 636366610 ≠ iter k 5727299489 ∧
    iter k 1272639250 ≠ iter k 11453753249 ∧
    iter k 2544594706 ≠ iter k 22901352353 ∧
    iter k 651445956370 ≠ iter k 5863013607329 ∧
    iter k 563038909656850 ≠ iter k 5067350186911649 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2157
