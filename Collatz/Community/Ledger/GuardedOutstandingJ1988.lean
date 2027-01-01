set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1988.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1988, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1988 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1988.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1988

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










/-- Cell 0 at j = 1988: u = 0 + 1988*2 = 3976, B = 2290258, arrivals 88/229. -/
theorem cell0_arrivals :
    iter 88 2290258 = 1 ∧ iter 229 20612321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2290258 ↔ P 20612321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2290258 ≠ iter k 20612321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1988: u = 1 + 1988*4 = 7953, B = 4581010, arrivals 146/57. -/
theorem cell1_arrivals :
    iter 146 4581010 = 1 ∧ iter 57 41229089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4581010 ↔ P 41229089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4581010 ≠ iter k 41229089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1988: u = 7 + 1988*8 = 15911, B = 9164818, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 9164818 = 1 ∧ iter 90 82483361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9164818 ↔ P 82483361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 767. -/
theorem cell2_meet : iter 50 9164818 = iter 50 82483361 := by
  decide +kernel
/-- Cell 3 at j = 1988: u = 11 + 1988*16 = 31819, B = 18327826, arrivals 148/129. -/
theorem cell3_arrivals :
    iter 148 18327826 = 1 ∧ iter 129 164950433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18327826 ↔ P 164950433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18327826 ≠ iter k 164950433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1988: u = 19 + 1988*32 = 63635, B = 36653842, arrivals 149/206. -/
theorem cell4_arrivals :
    iter 149 36653842 = 1 ∧ iter 206 329884577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36653842 ↔ P 329884577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36653842 ≠ iter k 329884577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1988: u = 3 + 1988*64 = 127235, B = 73287442, arrivals 85/131. -/
theorem cell5_arrivals :
    iter 85 73287442 = 1 ∧ iter 131 659586977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73287442 ↔ P 659586977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 73287442 = iter 130 659586977 := by
  decide +kernel
/-- Cell 6 at j = 1988: u = 99 + 1988*128 = 254563, B = 146628370, arrivals 94/151. -/
theorem cell6_arrivals :
    iter 94 146628370 = 1 ∧ iter 151 1319655329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146628370 ↔ P 1319655329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146628370 ≠ iter k 1319655329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1988: u = 35 + 1988*256 = 508963, B = 293162770, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 293162770 = 1 ∧ iter 114 2638464929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293162770 ↔ P 2638464929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29349380. -/
theorem cell7_meet : iter 16 293162770 = iter 16 2638464929 := by
  decide +kernel
/-- Cell 8 at j = 1988: u = 419 + 1988*512 = 1018275, B = 586526482, arrivals 172/153. -/
theorem cell8_arrivals :
    iter 172 586526482 = 1 ∧ iter 153 5278738337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586526482 ↔ P 5278738337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 586526482 ≠ iter k 5278738337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1988: u = 675 + 1988*1024 = 2036387, B = 1172958994, arrivals 116/154. -/
theorem cell9_arrivals :
    iter 116 1172958994 = 1 ∧ iter 154 10556630945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172958994 ↔ P 10556630945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 1172958994 = iter 153 10556630945 := by
  decide +kernel
/-- Cell 10 at j = 1988: u = 163 + 1988*2048 = 4071587, B = 2345234194, arrivals 136/98. -/
theorem cell10_arrivals :
    iter 136 2345234194 = 1 ∧ iter 98 21107107745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2345234194 ↔ P 21107107745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2345234194 = iter 135 21107107745 := by
  decide +kernel
/-- Cell 11 at j = 1988: u = 1187 + 1988*4096 = 8144035, B = 4690964242, arrivals 156/167. -/
theorem cell11_arrivals :
    iter 156 4690964242 = 1 ∧ iter 167 42218678177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4690964242 ↔ P 42218678177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4690964242 ≠ iter k 42218678177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1988: u = 7331 + 1988*8192 = 16293027, B = 9384783634, arrivals 119/260. -/
theorem cell12_arrivals :
    iter 119 9384783634 = 1 ∧ iter 260 84463052705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9384783634 ↔ P 84463052705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9384783634 ≠ iter k 84463052705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1988: u = 3235 + 1988*16384 = 32574627, B = 18762985234, arrivals 139/139. -/
theorem cell13_arrivals :
    iter 139 18762985234 = 1 ∧ iter 139 168866867105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18762985234 ↔ P 168866867105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 200. -/
theorem cell13_meet : iter 120 18762985234 = iter 120 168866867105 := by
  decide +kernel
/-- Cell 14 at j = 1988: u = 11427 + 1988*32768 = 65154211, B = 37528825618, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 37528825618 = 1 ∧ iter 140 337759430561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37528825618 ↔ P 337759430561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 121, value 200. -/
theorem cell14_meet : iter 121 37528825618 = iter 121 337759430561 := by
  decide +kernel
/-- Cell 16 at j = 1988: u = 27811 + 1988*131072 = 260598947, B = 150104993554, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 150104993554 = 1 ∧ iter 142 1350944941985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150104993554 ↔ P 1350944941985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 114, value 1262. -/
theorem cell16_meet : iter 114 150104993554 = iter 114 1350944941985 := by
  decide +kernel
/-- Cell 17 at j = 1988: u = 224419 + 1988*262144 = 521366691, B = 300307214098, arrivals 143/143. -/
theorem cell17_arrivals :
    iter 143 300307214098 = 1 ∧ iter 143 2702764926881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300307214098 ↔ P 2702764926881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 121, value 533. -/
theorem cell17_meet : iter 121 300307214098 = iter 121 2702764926881 := by
  decide +kernel
/-- Cell 18 at j = 1988: u = 93347 + 1988*524288 = 1042377891, B = 600409665298, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 600409665298 = 1 ∧ iter 144 5403686987681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600409665298 ↔ P 5403686987681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 200. -/
theorem cell18_meet : iter 125 600409665298 = iter 125 5403686987681 := by
  decide +kernel
/-- Cell 28 at j = 1988: u = 409824419 + 1988*452984832 = 900943670435, B = 518943554170642, arrivals 149/152. -/
theorem cell28_arrivals :
    iter 149 518943554170642 = 1 ∧ iter 152 4670491987535777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518943554170642 ↔ P 4670491987535777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 518943554170642 ≠ iter k 4670491987535777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1988: [0, 1, 3, 4, 6, 8, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2290258 ≠ iter k 20612321 ∧
    iter k 4581010 ≠ iter k 41229089 ∧
    iter k 18327826 ≠ iter k 164950433 ∧
    iter k 36653842 ≠ iter k 329884577 ∧
    iter k 146628370 ≠ iter k 1319655329 ∧
    iter k 586526482 ≠ iter k 5278738337 ∧
    iter k 4690964242 ≠ iter k 42218678177 ∧
    iter k 9384783634 ≠ iter k 84463052705 ∧
    iter k 518943554170642 ≠ iter k 4670491987535777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1988
