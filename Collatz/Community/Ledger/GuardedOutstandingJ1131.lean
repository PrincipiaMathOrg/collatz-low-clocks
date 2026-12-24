set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1131.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1131, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1131 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1131.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1131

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










/-- Cell 0 at j = 1131: u = 0 + 1131*2 = 2262, B = 1302994, arrivals 122/130. -/
theorem cell0_arrivals :
    iter 122 1302994 = 1 ∧ iter 130 11726945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1302994 ↔ P 11726945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1302994 = iter 129 11726945 := by
  decide +kernel
/-- Cell 1 at j = 1131: u = 1 + 1131*4 = 4525, B = 2606482, arrivals 207/131. -/
theorem cell1_arrivals :
    iter 207 2606482 = 1 ∧ iter 131 23458337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2606482 ↔ P 23458337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 206, value 2. -/
theorem cell1_meet : iter 206 2606482 = iter 206 23458337 := by
  decide +kernel
/-- Cell 2 at j = 1131: u = 7 + 1131*8 = 9055, B = 5215762, arrivals 124/132. -/
theorem cell2_arrivals :
    iter 124 5215762 = 1 ∧ iter 132 46941857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5215762 ↔ P 46941857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5215762 = iter 131 46941857 := by
  decide +kernel
/-- Cell 3 at j = 1131: u = 11 + 1131*16 = 18107, B = 10429714, arrivals 125/163. -/
theorem cell3_arrivals :
    iter 125 10429714 = 1 ∧ iter 163 93867425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10429714 ↔ P 93867425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 10429714 = iter 162 93867425 := by
  decide +kernel
/-- Cell 4 at j = 1131: u = 19 + 1131*32 = 36211, B = 20857618, arrivals 137/191. -/
theorem cell4_arrivals :
    iter 137 20857618 = 1 ∧ iter 191 187718561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20857618 ↔ P 187718561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 20857618 = iter 190 187718561 := by
  decide +kernel
/-- Cell 5 at j = 1131: u = 3 + 1131*64 = 72387, B = 41694994, arrivals 127/276. -/
theorem cell5_arrivals :
    iter 127 41694994 = 1 ∧ iter 276 375254945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41694994 ↔ P 375254945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41694994 ≠ iter k 375254945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1131: u = 99 + 1131*128 = 144867, B = 83443474, arrivals 139/166. -/
theorem cell6_arrivals :
    iter 139 83443474 = 1 ∧ iter 166 750991265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83443474 ↔ P 750991265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 83443474 ≠ iter k 750991265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1131: u = 35 + 1131*256 = 289571, B = 166792978, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 166792978 = 1 ∧ iter 137 1501136801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166792978 ↔ P 1501136801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 84534293. -/
theorem cell7_meet : iter 20 166792978 = iter 20 1501136801 := by
  decide +kernel
/-- Cell 8 at j = 1131: u = 419 + 1131*512 = 579491, B = 333786898, arrivals 138/141. -/
theorem cell8_arrivals :
    iter 138 333786898 = 1 ∧ iter 141 3004082081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333786898 ↔ P 3004082081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 333786898 ≠ iter k 3004082081 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1131: u = 675 + 1131*1024 = 1158819, B = 667479826, arrivals 139/112. -/
theorem cell9_arrivals :
    iter 139 667479826 = 1 ∧ iter 112 6007318433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667479826 ↔ P 6007318433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 667479826 ≠ iter k 6007318433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1131: u = 163 + 1131*2048 = 2316451, B = 1334275858, arrivals 151/151. -/
theorem cell10_arrivals :
    iter 151 1334275858 = 1 ∧ iter 151 12008482721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1334275858 ↔ P 12008482721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 30, value 1981172. -/
theorem cell10_meet : iter 30 1334275858 = iter 30 12008482721 := by
  decide +kernel
/-- Cell 11 at j = 1131: u = 1187 + 1131*4096 = 4633763, B = 2669047570, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 2669047570 = 1 ∧ iter 160 24021428129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2669047570 ↔ P 24021428129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 34445. -/
theorem cell11_meet : iter 105 2669047570 = iter 105 24021428129 := by
  decide +kernel
/-- Cell 12 at j = 1131: u = 7331 + 1131*8192 = 9272483, B = 5340950290, arrivals 134/172. -/
theorem cell12_arrivals :
    iter 134 5340950290 = 1 ∧ iter 172 48068552609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5340950290 ↔ P 48068552609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 5340950290 = iter 171 48068552609 := by
  decide +kernel
/-- Cell 13 at j = 1131: u = 3235 + 1131*16384 = 18533539, B = 10675318546, arrivals 154/146. -/
theorem cell13_arrivals :
    iter 154 10675318546 = 1 ∧ iter 146 96077866913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10675318546 ↔ P 96077866913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 10675318546 = iter 153 96077866913 := by
  decide +kernel
/-- Cell 14 at j = 1131: u = 11427 + 1131*32768 = 37072035, B = 21353492242, arrivals 174/201. -/
theorem cell14_arrivals :
    iter 174 21353492242 = 1 ∧ iter 201 192181430177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21353492242 ↔ P 192181430177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21353492242 ≠ iter k 192181430177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1131: u = 27811 + 1131*131072 = 148270243, B = 85403660050, arrivals 165/203. -/
theorem cell16_arrivals :
    iter 165 85403660050 = 1 ∧ iter 203 768632940449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85403660050 ↔ P 768632940449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 85403660050 = iter 202 768632940449 := by
  decide +kernel
/-- Cell 17 at j = 1131: u = 224419 + 1131*262144 = 296709283, B = 170904547090, arrivals 150/207. -/
theorem cell17_arrivals :
    iter 150 170904547090 = 1 ∧ iter 207 1538140923809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170904547090 ↔ P 1538140923809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 170904547090 ≠ iter k 1538140923809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1131: u = 93347 + 1131*524288 = 593063075, B = 341604331282, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 341604331282 = 1 ∧ iter 151 3074438981537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341604331282 ↔ P 3074438981537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 32134016. -/
theorem cell18_meet : iter 53 341604331282 = iter 53 3074438981537 := by
  decide +kernel
/-- Cell 28 at j = 1131: u = 409824419 + 1131*452984832 = 512735669411, B = 295335745580818, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 295335745580818 = 1 ∧ iter 229 2658021710227361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295335745580818 ↔ P 2658021710227361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 52031791244. -/
theorem cell28_meet : iter 41 295335745580818 = iter 41 2658021710227361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1131: [5, 6, 8, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 41694994 ≠ iter k 375254945 ∧
    iter k 83443474 ≠ iter k 750991265 ∧
    iter k 333786898 ≠ iter k 3004082081 ∧
    iter k 667479826 ≠ iter k 6007318433 ∧
    iter k 21353492242 ≠ iter k 192181430177 ∧
    iter k 170904547090 ≠ iter k 1538140923809 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1131
