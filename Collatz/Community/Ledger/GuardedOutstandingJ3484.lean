set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3484.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3484, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3484 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3484.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3484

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










/-- Cell 0 at j = 3484: u = 0 + 3484*2 = 6968, B = 4013650, arrivals 49/103. -/
theorem cell0_arrivals :
    iter 49 4013650 = 1 ∧ iter 103 36122849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4013650 ↔ P 36122849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 4013650 = iter 102 36122849 := by
  decide +kernel
/-- Cell 1 at j = 3484: u = 1 + 3484*4 = 13937, B = 8027794, arrivals 66/112. -/
theorem cell1_arrivals :
    iter 66 8027794 = 1 ∧ iter 112 72250145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8027794 ↔ P 72250145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 8027794 = iter 111 72250145 := by
  decide +kernel
/-- Cell 2 at j = 3484: u = 7 + 3484*8 = 27879, B = 16058386, arrivals 151/132. -/
theorem cell2_arrivals :
    iter 151 16058386 = 1 ∧ iter 132 144525473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16058386 ↔ P 144525473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16058386 ≠ iter k 144525473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3484: u = 11 + 3484*16 = 55755, B = 32114962, arrivals 152/198. -/
theorem cell3_arrivals :
    iter 152 32114962 = 1 ∧ iter 198 289034657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32114962 ↔ P 289034657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 32114962 = iter 197 289034657 := by
  decide +kernel
/-- Cell 4 at j = 3484: u = 19 + 3484*32 = 111507, B = 64228114, arrivals 164/153. -/
theorem cell4_arrivals :
    iter 164 64228114 = 1 ∧ iter 153 578053025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64228114 ↔ P 578053025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64228114 ≠ iter k 578053025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3484: u = 3 + 3484*64 = 222979, B = 128435986, arrivals 192/116. -/
theorem cell5_arrivals :
    iter 192 128435986 = 1 ∧ iter 116 1155923873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128435986 ↔ P 1155923873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 128435986 = iter 191 1155923873 := by
  decide +kernel
/-- Cell 6 at j = 3484: u = 99 + 3484*128 = 446051, B = 256925458, arrivals 147/117. -/
theorem cell6_arrivals :
    iter 147 256925458 = 1 ∧ iter 117 2312329121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256925458 ↔ P 2312329121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 256925458 = iter 146 2312329121 := by
  decide +kernel
/-- Cell 7 at j = 3484: u = 35 + 3484*256 = 891939, B = 513756946, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 513756946 = 1 ∧ iter 118 4623812513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513756946 ↔ P 4623812513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51433706. -/
theorem cell7_meet : iter 16 513756946 = iter 16 4623812513 := by
  decide +kernel
/-- Cell 8 at j = 3484: u = 419 + 3484*512 = 1784227, B = 1027714834, arrivals 119/138. -/
theorem cell8_arrivals :
    iter 119 1027714834 = 1 ∧ iter 138 9249433505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027714834 ↔ P 9249433505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1027714834 ≠ iter k 9249433505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3484: u = 675 + 3484*1024 = 3568291, B = 2055335698, arrivals 280/177. -/
theorem cell9_arrivals :
    iter 280 2055335698 = 1 ∧ iter 177 18498021281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2055335698 ↔ P 18498021281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2055335698 ≠ iter k 18498021281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3484: u = 163 + 3484*2048 = 7135395, B = 4109987602, arrivals 113/216. -/
theorem cell10_arrivals :
    iter 113 4109987602 = 1 ∧ iter 216 36989888417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4109987602 ↔ P 36989888417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4109987602 ≠ iter k 36989888417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3484: u = 1187 + 3484*4096 = 14271651, B = 8220471058, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8220471058 = 1 ∧ iter 179 73984239521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8220471058 ↔ P 73984239521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 48823976. -/
theorem cell11_meet : iter 28 8220471058 = iter 28 73984239521 := by
  decide +kernel
/-- Cell 12 at j = 3484: u = 7331 + 3484*8192 = 28548259, B = 16443797266, arrivals 161/172. -/
theorem cell12_arrivals :
    iter 161 16443797266 = 1 ∧ iter 172 147994175393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16443797266 ↔ P 147994175393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16443797266 ≠ iter k 147994175393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3484: u = 3235 + 3484*16384 = 57085091, B = 32881012498, arrivals 124/189. -/
theorem cell13_arrivals :
    iter 124 32881012498 = 1 ∧ iter 189 295929112481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32881012498 ↔ P 295929112481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32881012498 ≠ iter k 295929112481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3484: u = 11427 + 3484*32768 = 114175139, B = 65764880146, arrivals 182/93. -/
theorem cell14_arrivals :
    iter 182 65764880146 = 1 ∧ iter 93 591883921313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65764880146 ↔ P 591883921313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65764880146 ≠ iter k 591883921313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3484: u = 27811 + 3484*131072 = 456682659, B = 263049211666, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 263049211666 = 1 ∧ iter 127 2367442904993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263049211666 ↔ P 2367442904993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 58061. -/
theorem cell16_meet : iter 76 263049211666 = iter 76 2367442904993 := by
  decide +kernel
/-- Cell 17 at j = 3484: u = 224419 + 3484*262144 = 913534115, B = 526195650322, arrivals 185/166. -/
theorem cell17_arrivals :
    iter 185 526195650322 = 1 ∧ iter 166 4735760852897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526195650322 ↔ P 4735760852897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 526195650322 ≠ iter k 4735760852897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3484: u = 93347 + 3484*524288 = 1826712739, B = 1052186537746, arrivals 205/289. -/
theorem cell18_arrivals :
    iter 205 1052186537746 = 1 ∧ iter 289 9469678839713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052186537746 ↔ P 9469678839713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 288, value 2. -/
theorem cell18_meet : iter 288 1052186537746 = iter 288 9469678839713 := by
  decide +kernel
/-- Cell 28 at j = 3484: u = 409824419 + 3484*452984832 = 1578608979107, B = 909278771965714, arrivals 202/218. -/
theorem cell28_arrivals :
    iter 202 909278771965714 = 1 ∧ iter 218 8183508947691425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909278771965714 ↔ P 8183508947691425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 909278771965714 = iter 217 8183508947691425 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3484: [2, 4, 8, 9, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16058386 ≠ iter k 144525473 ∧
    iter k 64228114 ≠ iter k 578053025 ∧
    iter k 1027714834 ≠ iter k 9249433505 ∧
    iter k 2055335698 ≠ iter k 18498021281 ∧
    iter k 4109987602 ≠ iter k 36989888417 ∧
    iter k 16443797266 ≠ iter k 147994175393 ∧
    iter k 32881012498 ≠ iter k 295929112481 ∧
    iter k 65764880146 ≠ iter k 591883921313 ∧
    iter k 526195650322 ≠ iter k 4735760852897 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3484
