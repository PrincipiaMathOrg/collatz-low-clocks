set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 231.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 231, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 231 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 231.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ231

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










/-- Cell 0 at j = 231: u = 0 + 231*2 = 462, B = 266194, arrivals 88/69. -/
theorem cell0_arrivals :
    iter 88 266194 = 1 ∧ iter 69 2395745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266194 ↔ P 2395745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 266194 ≠ iter k 2395745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 231: u = 1 + 231*4 = 925, B = 532882, arrivals 51/135. -/
theorem cell1_arrivals :
    iter 51 532882 = 1 ∧ iter 135 4795937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532882 ↔ P 4795937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 532882 = iter 134 4795937 := by
  decide +kernel
/-- Cell 2 at j = 231: u = 7 + 231*8 = 1855, B = 1068562, arrivals 82/98. -/
theorem cell2_arrivals :
    iter 82 1068562 = 1 ∧ iter 98 9617057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068562 ↔ P 9617057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 1068562 = iter 97 9617057 := by
  decide +kernel
/-- Cell 3 at j = 231: u = 11 + 231*16 = 3707, B = 2135314, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 2135314 = 1 ∧ iter 156 19217825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2135314 ↔ P 19217825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 90, value 47. -/
theorem cell3_meet : iter 90 2135314 = iter 90 19217825 := by
  decide +kernel
/-- Cell 4 at j = 231: u = 19 + 231*32 = 7411, B = 4268818, arrivals 68/73. -/
theorem cell4_arrivals :
    iter 68 4268818 = 1 ∧ iter 73 38419361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4268818 ↔ P 38419361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4268818 ≠ iter k 38419361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 231: u = 3 + 231*64 = 14787, B = 8517394, arrivals 93/150. -/
theorem cell5_arrivals :
    iter 93 8517394 = 1 ∧ iter 150 76656545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8517394 ↔ P 76656545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8517394 ≠ iter k 76656545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 231: u = 99 + 231*128 = 29667, B = 17088274, arrivals 70/140. -/
theorem cell6_arrivals :
    iter 70 17088274 = 1 ∧ iter 140 153794465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17088274 ↔ P 153794465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 17088274 = iter 139 153794465 := by
  decide +kernel
/-- Cell 7 at j = 231: u = 35 + 231*256 = 59171, B = 34082578, arrivals 95/71. -/
theorem cell7_arrivals :
    iter 95 34082578 = 1 ∧ iter 71 306743201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34082578 ↔ P 306743201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 94, value 2. -/
theorem cell7_meet : iter 94 34082578 = iter 94 306743201 := by
  decide +kernel
/-- Cell 8 at j = 231: u = 419 + 231*512 = 118691, B = 68366098, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 68366098 = 1 ∧ iter 134 615294881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68366098 ↔ P 615294881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 63, value 13736. -/
theorem cell8_meet : iter 63 68366098 = iter 63 615294881 := by
  decide +kernel
/-- Cell 9 at j = 231: u = 675 + 231*1024 = 237219, B = 136638226, arrivals 73/162. -/
theorem cell9_arrivals :
    iter 73 136638226 = 1 ∧ iter 162 1229744033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136638226 ↔ P 1229744033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 136638226 ≠ iter k 1229744033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 231: u = 163 + 231*2048 = 473251, B = 272592658, arrivals 136/201. -/
theorem cell10_arrivals :
    iter 136 272592658 = 1 ∧ iter 201 2453333921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272592658 ↔ P 2453333921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 272592658 ≠ iter k 2453333921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 231: u = 1187 + 231*4096 = 947363, B = 545681170, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 545681170 = 1 ∧ iter 91 4911130529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545681170 ↔ P 4911130529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 17111. -/
theorem cell11_meet : iter 53 545681170 = iter 53 4911130529 := by
  decide +kernel
/-- Cell 12 at j = 231: u = 7331 + 231*8192 = 1899683, B = 1094217490, arrivals 100/230. -/
theorem cell12_arrivals :
    iter 100 1094217490 = 1 ∧ iter 230 9847957409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094217490 ↔ P 9847957409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 1094217490 = iter 229 9847957409 := by
  decide +kernel
/-- Cell 13 at j = 231: u = 3235 + 231*16384 = 3787939, B = 2181852946, arrivals 250/158. -/
theorem cell13_arrivals :
    iter 250 2181852946 = 1 ∧ iter 158 19636676513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2181852946 ↔ P 19636676513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 249, value 2. -/
theorem cell13_meet : iter 249 2181852946 = iter 249 19636676513 := by
  decide +kernel
/-- Cell 14 at j = 231: u = 11427 + 231*32768 = 7580835, B = 4366561042, arrivals 94/178. -/
theorem cell14_arrivals :
    iter 94 4366561042 = 1 ∧ iter 178 39299049377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4366561042 ↔ P 39299049377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 4366561042 = iter 177 39299049377 := by
  decide +kernel
/-- Cell 16 at j = 231: u = 27811 + 231*131072 = 30305443, B = 17455935250, arrivals 164/96. -/
theorem cell16_arrivals :
    iter 164 17455935250 = 1 ∧ iter 96 157103417249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17455935250 ↔ P 157103417249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 17455935250 = iter 163 157103417249 := by
  decide +kernel
/-- Cell 17 at j = 231: u = 224419 + 231*262144 = 60779683, B = 35009097490, arrivals 81/181. -/
theorem cell17_arrivals :
    iter 81 35009097490 = 1 ∧ iter 181 315081877409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35009097490 ↔ P 315081877409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 35009097490 = iter 180 315081877409 := by
  decide +kernel
/-- Cell 18 at j = 231: u = 93347 + 231*524288 = 121203875, B = 69813432082, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 69813432082 = 1 ∧ iter 182 628320888737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69813432082 ↔ P 628320888737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 554735. -/
theorem cell18_meet : iter 74 69813432082 = iter 74 628320888737 := by
  decide +kernel
/-- Cell 28 at j = 231: u = 409824419 + 231*452984832 = 105049320611, B = 60508408672018, arrivals 141/141. -/
theorem cell28_arrivals :
    iter 141 60508408672018 = 1 ∧ iter 141 544575678048161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60508408672018 ↔ P 544575678048161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 3553425704. -/
theorem cell28_meet : iter 41 60508408672018 = iter 41 544575678048161 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 231: [0, 4, 5, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 266194 ≠ iter k 2395745 ∧
    iter k 4268818 ≠ iter k 38419361 ∧
    iter k 8517394 ≠ iter k 76656545 ∧
    iter k 136638226 ≠ iter k 1229744033 ∧
    iter k 272592658 ≠ iter k 2453333921 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ231
