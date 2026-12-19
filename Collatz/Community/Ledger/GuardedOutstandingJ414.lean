set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 414.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 414, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 414 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 414.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ414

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










/-- Cell 0 at j = 414: u = 0 + 414*2 = 828, B = 477010, arrivals 84/111. -/
theorem cell0_arrivals :
    iter 84 477010 = 1 ∧ iter 111 4293089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477010 ↔ P 4293089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 477010 ≠ iter k 4293089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 414: u = 1 + 414*4 = 1657, B = 954514, arrivals 112/69. -/
theorem cell1_arrivals :
    iter 112 954514 = 1 ∧ iter 69 8590625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954514 ↔ P 8590625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 954514 ≠ iter k 8590625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 414: u = 7 + 414*8 = 3319, B = 1911826, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 1911826 = 1 ∧ iter 121 17206433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1911826 ↔ P 17206433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1911826 ≠ iter k 17206433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 414: u = 11 + 414*16 = 6635, B = 3821842, arrivals 133/84. -/
theorem cell3_arrivals :
    iter 133 3821842 = 1 ∧ iter 84 34396577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3821842 ↔ P 34396577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3821842 ≠ iter k 34396577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 414: u = 19 + 414*32 = 13267, B = 7641874, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 7641874 = 1 ∧ iter 142 68776865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7641874 ↔ P 68776865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 88535. -/
theorem cell4_meet : iter 73 7641874 = iter 73 68776865 := by
  decide +kernel
/-- Cell 5 at j = 414: u = 3 + 414*64 = 26499, B = 15263506, arrivals 116/154. -/
theorem cell5_arrivals :
    iter 116 15263506 = 1 ∧ iter 154 137371553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15263506 ↔ P 137371553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 15263506 = iter 153 137371553 := by
  decide +kernel
/-- Cell 6 at j = 414: u = 99 + 414*128 = 53091, B = 30580498, arrivals 109/144. -/
theorem cell6_arrivals :
    iter 109 30580498 = 1 ∧ iter 144 275224481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30580498 ↔ P 275224481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 30580498 ≠ iter k 275224481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 414: u = 35 + 414*256 = 106019, B = 61067026, arrivals 164/91. -/
theorem cell7_arrivals :
    iter 164 61067026 = 1 ∧ iter 91 549603233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61067026 ↔ P 549603233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 61067026 ≠ iter k 549603233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 414: u = 419 + 414*512 = 212387, B = 122334994, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 122334994 = 1 ∧ iter 100 1101014945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122334994 ↔ P 1101014945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 13778228. -/
theorem cell8_meet : iter 19 122334994 = iter 19 1101014945 := by
  decide +kernel
/-- Cell 9 at j = 414: u = 675 + 414*1024 = 424611, B = 244576018, arrivals 139/93. -/
theorem cell9_arrivals :
    iter 139 244576018 = 1 ∧ iter 93 2201184161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244576018 ↔ P 2201184161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 244576018 = iter 138 2201184161 := by
  decide +kernel
/-- Cell 10 at j = 414: u = 163 + 414*2048 = 848035, B = 488468242, arrivals 167/213. -/
theorem cell10_arrivals :
    iter 167 488468242 = 1 ∧ iter 213 4396214177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488468242 ↔ P 4396214177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 488468242 = iter 212 4396214177 := by
  decide +kernel
/-- Cell 11 at j = 414: u = 1187 + 414*4096 = 1696931, B = 977432338, arrivals 79/79. -/
theorem cell11_arrivals :
    iter 79 977432338 = 1 ∧ iter 79 8796891041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977432338 ↔ P 8796891041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 11610560. -/
theorem cell11_meet : iter 27 977432338 = iter 27 8796891041 := by
  decide +kernel
/-- Cell 12 at j = 414: u = 7331 + 414*8192 = 3398819, B = 1957719826, arrivals 123/104. -/
theorem cell12_arrivals :
    iter 123 1957719826 = 1 ∧ iter 104 17619478433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1957719826 ↔ P 17619478433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1957719826 ≠ iter k 17619478433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 414: u = 3235 + 414*16384 = 6786211, B = 3908857618, arrivals 178/216. -/
theorem cell13_arrivals :
    iter 178 3908857618 = 1 ∧ iter 216 35179718561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3908857618 ↔ P 35179718561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 3908857618 = iter 215 35179718561 := by
  decide +kernel
/-- Cell 14 at j = 414: u = 11427 + 414*32768 = 13577379, B = 7820570386, arrivals 190/152. -/
theorem cell14_arrivals :
    iter 190 7820570386 = 1 ∧ iter 152 70385133473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7820570386 ↔ P 70385133473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 7820570386 = iter 189 70385133473 := by
  decide +kernel
/-- Cell 16 at j = 414: u = 27811 + 414*131072 = 54291619, B = 31271972626, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 31271972626 = 1 ∧ iter 154 281447753633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31271972626 ↔ P 281447753633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 3354554. -/
theorem cell16_meet : iter 75 31271972626 = iter 75 281447753633 := by
  decide +kernel
/-- Cell 17 at j = 414: u = 224419 + 414*262144 = 108752035, B = 62641172242, arrivals 147/212. -/
theorem cell17_arrivals :
    iter 147 62641172242 = 1 ∧ iter 212 563770550177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62641172242 ↔ P 563770550177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 62641172242 ≠ iter k 563770550177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 414: u = 93347 + 414*524288 = 217148579, B = 125077581586, arrivals 175/156. -/
theorem cell18_arrivals :
    iter 175 125077581586 = 1 ∧ iter 156 1125698234273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125077581586 ↔ P 1125698234273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 125077581586 ≠ iter k 1125698234273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 414: u = 409824419 + 414*452984832 = 187945544867, B = 108256633843474, arrivals 245/310. -/
theorem cell28_arrivals :
    iter 245 108256633843474 = 1 ∧ iter 310 974309704591265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108256633843474 ↔ P 974309704591265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 108256633843474 ≠ iter k 974309704591265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 414: [0, 1, 2, 3, 6, 7, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 477010 ≠ iter k 4293089 ∧
    iter k 954514 ≠ iter k 8590625 ∧
    iter k 1911826 ≠ iter k 17206433 ∧
    iter k 3821842 ≠ iter k 34396577 ∧
    iter k 30580498 ≠ iter k 275224481 ∧
    iter k 61067026 ≠ iter k 549603233 ∧
    iter k 1957719826 ≠ iter k 17619478433 ∧
    iter k 62641172242 ≠ iter k 563770550177 ∧
    iter k 125077581586 ≠ iter k 1125698234273 ∧
    iter k 108256633843474 ≠ iter k 974309704591265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ414
