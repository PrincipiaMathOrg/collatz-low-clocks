set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4156.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4156, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4156 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4156.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4156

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










/-- Cell 0 at j = 4156: u = 0 + 4156*2 = 8312, B = 4787794, arrivals 97/97. -/
theorem cell0_arrivals :
    iter 97 4787794 = 1 ∧ iter 97 43090145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4787794 ↔ P 43090145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 344. -/
theorem cell0_meet : iter 74 4787794 = iter 74 43090145 := by
  decide +kernel
/-- Cell 1 at j = 4156: u = 1 + 4156*4 = 16625, B = 9576082, arrivals 82/155. -/
theorem cell1_arrivals :
    iter 82 9576082 = 1 ∧ iter 155 86184737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9576082 ↔ P 86184737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9576082 ≠ iter k 86184737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4156: u = 7 + 4156*8 = 33255, B = 19154962, arrivals 194/194. -/
theorem cell2_arrivals :
    iter 194 19154962 = 1 ∧ iter 194 172394657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19154962 ↔ P 172394657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 47, value 38441. -/
theorem cell2_meet : iter 47 19154962 = iter 47 172394657 := by
  decide +kernel
/-- Cell 3 at j = 4156: u = 11 + 4156*16 = 66507, B = 38308114, arrivals 100/138. -/
theorem cell3_arrivals :
    iter 100 38308114 = 1 ∧ iter 138 344773025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38308114 ↔ P 344773025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 38308114 = iter 137 344773025 := by
  decide +kernel
/-- Cell 4 at j = 4156: u = 19 + 4156*32 = 133011, B = 76614418, arrivals 188/158. -/
theorem cell4_arrivals :
    iter 188 76614418 = 1 ∧ iter 158 689529761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76614418 ↔ P 689529761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 76614418 = iter 187 689529761 := by
  decide +kernel
/-- Cell 5 at j = 4156: u = 3 + 4156*64 = 265987, B = 153208594, arrivals 178/159. -/
theorem cell5_arrivals :
    iter 178 153208594 = 1 ∧ iter 159 1378877345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153208594 ↔ P 1378877345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 153208594 ≠ iter k 1378877345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4156: u = 99 + 4156*128 = 532067, B = 306470674, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 306470674 = 1 ∧ iter 133 2758236065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306470674 ↔ P 2758236065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 19415747. -/
theorem cell6_meet : iter 23 306470674 = iter 23 2758236065 := by
  decide +kernel
/-- Cell 7 at j = 4156: u = 35 + 4156*256 = 1063971, B = 612847378, arrivals 188/188. -/
theorem cell7_arrivals :
    iter 188 612847378 = 1 ∧ iter 188 5515626401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612847378 ↔ P 5515626401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61353938. -/
theorem cell7_meet : iter 16 612847378 = iter 16 5515626401 := by
  decide +kernel
/-- Cell 8 at j = 4156: u = 419 + 4156*512 = 2128291, B = 1225895698, arrivals 116/105. -/
theorem cell8_arrivals :
    iter 116 1225895698 = 1 ∧ iter 105 11033061281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1225895698 ↔ P 11033061281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1225895698 ≠ iter k 11033061281 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4156: u = 675 + 4156*1024 = 4256419, B = 2451697426, arrivals 106/158. -/
theorem cell9_arrivals :
    iter 106 2451697426 = 1 ∧ iter 158 22065276833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2451697426 ↔ P 22065276833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2451697426 = iter 157 22065276833 := by
  decide +kernel
/-- Cell 10 at j = 4156: u = 163 + 4156*2048 = 8511651, B = 4902711058, arrivals 107/183. -/
theorem cell10_arrivals :
    iter 107 4902711058 = 1 ∧ iter 183 44124399521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4902711058 ↔ P 44124399521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4902711058 = iter 182 44124399521 := by
  decide +kernel
/-- Cell 11 at j = 4156: u = 1187 + 4156*4096 = 17024163, B = 9805917970, arrivals 81/81. -/
theorem cell11_arrivals :
    iter 81 9805917970 = 1 ∧ iter 81 88253261729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9805917970 ↔ P 88253261729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 77653928. -/
theorem cell11_meet : iter 26 9805917970 = iter 26 88253261729 := by
  decide +kernel
/-- Cell 12 at j = 4156: u = 7331 + 4156*8192 = 34053283, B = 19614691090, arrivals 204/204. -/
theorem cell12_arrivals :
    iter 204 19614691090 = 1 ∧ iter 204 176532219809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19614691090 ↔ P 176532219809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 106, value 14060. -/
theorem cell12_meet : iter 106 19614691090 = iter 106 176532219809 := by
  decide +kernel
/-- Cell 13 at j = 4156: u = 3235 + 4156*16384 = 68095139, B = 39222800146, arrivals 110/186. -/
theorem cell13_arrivals :
    iter 110 39222800146 = 1 ∧ iter 186 353005201313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39222800146 ↔ P 353005201313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 39222800146 = iter 185 353005201313 := by
  decide +kernel
/-- Cell 14 at j = 4156: u = 11427 + 4156*32768 = 136195235, B = 78448455442, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 78448455442 = 1 ∧ iter 187 706036098977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78448455442 ↔ P 706036098977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 4432691. -/
theorem cell14_meet : iter 68 78448455442 = iter 68 706036098977 := by
  decide +kernel
/-- Cell 16 at j = 4156: u = 27811 + 4156*131072 = 544763043, B = 313783512850, arrivals 170/208. -/
theorem cell16_arrivals :
    iter 170 313783512850 = 1 ∧ iter 208 2824051615649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313783512850 ↔ P 2824051615649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 313783512850 = iter 207 2824051615649 := by
  decide +kernel
/-- Cell 17 at j = 4156: u = 224419 + 4156*262144 = 1089694883, B = 627664252690, arrivals 117/114. -/
theorem cell17_arrivals :
    iter 117 627664252690 = 1 ∧ iter 114 5648978274209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627664252690 ↔ P 5648978274209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 627664252690 ≠ iter k 5648978274209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4156: u = 93347 + 4156*524288 = 2179034275, B = 1255123742482, arrivals 191/172. -/
theorem cell18_arrivals :
    iter 191 1255123742482 = 1 ∧ iter 172 11296113682337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255123742482 ↔ P 11296113682337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1255123742482 ≠ iter k 11296113682337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4156: u = 409824419 + 4156*452984832 = 1883014786211, B = 1084616516857618, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1084616516857618 = 1 ∧ iter 253 9761548651718561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084616516857618 ↔ P 9761548651718561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 6972951046124. -/
theorem cell28_meet : iter 58 1084616516857618 = iter 58 9761548651718561 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4156: [1, 5, 8, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9576082 ≠ iter k 86184737 ∧
    iter k 153208594 ≠ iter k 1378877345 ∧
    iter k 1225895698 ≠ iter k 11033061281 ∧
    iter k 627664252690 ≠ iter k 5648978274209 ∧
    iter k 1255123742482 ≠ iter k 11296113682337 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4156
