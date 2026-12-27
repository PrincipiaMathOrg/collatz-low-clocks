set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3256.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3256, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3256 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3256.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3256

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










/-- Cell 0 at j = 3256: u = 0 + 3256*2 = 6512, B = 3750994, arrivals 179/179. -/
theorem cell0_arrivals :
    iter 179 3750994 = 1 ∧ iter 179 33758945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3750994 ↔ P 33758945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 101621. -/
theorem cell0_meet : iter 48 3750994 = iter 48 33758945 := by
  decide +kernel
/-- Cell 1 at j = 3256: u = 1 + 3256*4 = 13025, B = 7502482, arrivals 107/218. -/
theorem cell1_arrivals :
    iter 107 7502482 = 1 ∧ iter 218 67522337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7502482 ↔ P 67522337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7502482 ≠ iter k 67522337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3256: u = 7 + 3256*8 = 26055, B = 15007762, arrivals 78/92. -/
theorem cell2_arrivals :
    iter 78 15007762 = 1 ∧ iter 92 135069857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15007762 ↔ P 135069857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 15007762 = iter 91 135069857 := by
  decide +kernel
/-- Cell 3 at j = 3256: u = 11 + 3256*16 = 52107, B = 30013714, arrivals 147/163. -/
theorem cell3_arrivals :
    iter 147 30013714 = 1 ∧ iter 163 270123425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30013714 ↔ P 270123425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 30013714 = iter 162 270123425 := by
  decide +kernel
/-- Cell 4 at j = 3256: u = 19 + 3256*32 = 104211, B = 60025618, arrivals 183/110. -/
theorem cell4_arrivals :
    iter 183 60025618 = 1 ∧ iter 110 540230561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60025618 ↔ P 540230561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60025618 ≠ iter k 540230561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3256: u = 3 + 3256*64 = 208387, B = 120030994, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 120030994 = 1 ∧ iter 119 1080278945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120030994 ↔ P 1080278945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 5413601. -/
theorem cell5_meet : iter 33 120030994 = iter 33 1080278945 := by
  decide +kernel
/-- Cell 6 at j = 3256: u = 99 + 3256*128 = 416867, B = 240115474, arrivals 96/231. -/
theorem cell6_arrivals :
    iter 96 240115474 = 1 ∧ iter 231 2161039265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240115474 ↔ P 2161039265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 240115474 ≠ iter k 2161039265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3256: u = 35 + 3256*256 = 833571, B = 480136978, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 480136978 = 1 ∧ iter 151 4321232801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480136978 ↔ P 4321232801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48067913. -/
theorem cell7_meet : iter 16 480136978 = iter 16 4321232801 := by
  decide +kernel
/-- Cell 8 at j = 3256: u = 419 + 3256*512 = 1667491, B = 960474898, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 960474898 = 1 ∧ iter 122 8644274081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960474898 ↔ P 8644274081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 72116957. -/
theorem cell8_meet : iter 18 960474898 = iter 18 8644274081 := by
  decide +kernel
/-- Cell 9 at j = 3256: u = 675 + 3256*1024 = 3334819, B = 1920855826, arrivals 99/115. -/
theorem cell9_arrivals :
    iter 99 1920855826 = 1 ∧ iter 115 17287702433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1920855826 ↔ P 17287702433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 114, value 2. -/
theorem cell9_meet : iter 114 1920855826 = iter 114 17287702433 := by
  decide +kernel
/-- Cell 10 at j = 3256: u = 163 + 3256*2048 = 6668451, B = 3841027858, arrivals 143/124. -/
theorem cell10_arrivals :
    iter 143 3841027858 = 1 ∧ iter 124 34569250721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3841027858 ↔ P 34569250721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3841027858 ≠ iter k 34569250721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3256: u = 1187 + 3256*4096 = 13337763, B = 7682551570, arrivals 274/152. -/
theorem cell11_arrivals :
    iter 274 7682551570 = 1 ∧ iter 152 69142964129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7682551570 ↔ P 69142964129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 273, value 2. -/
theorem cell11_meet : iter 273 7682551570 = iter 273 69142964129 := by
  decide +kernel
/-- Cell 12 at j = 3256: u = 7331 + 3256*8192 = 26680483, B = 15367958290, arrivals 118/134. -/
theorem cell12_arrivals :
    iter 118 15367958290 = 1 ∧ iter 134 138311624609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15367958290 ↔ P 138311624609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 15367958290 = iter 133 138311624609 := by
  decide +kernel
/-- Cell 13 at j = 3256: u = 3235 + 3256*16384 = 53349539, B = 30729334546, arrivals 154/192. -/
theorem cell13_arrivals :
    iter 154 30729334546 = 1 ∧ iter 192 276564010913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30729334546 ↔ P 276564010913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 30729334546 = iter 191 276564010913 := by
  decide +kernel
/-- Cell 14 at j = 3256: u = 11427 + 3256*32768 = 106704035, B = 61461524242, arrivals 136/155. -/
theorem cell14_arrivals :
    iter 136 61461524242 = 1 ∧ iter 155 553153718177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61461524242 ↔ P 553153718177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61461524242 ≠ iter k 553153718177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3256: u = 27811 + 3256*131072 = 426798243, B = 245835788050, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 245835788050 = 1 ∧ iter 195 2212522092449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245835788050 ↔ P 2212522092449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 32483225. -/
theorem cell16_meet : iter 43 245835788050 = iter 43 2212522092449 := by
  decide +kernel
/-- Cell 17 at j = 3256: u = 224419 + 3256*262144 = 853765283, B = 491768803090, arrivals 196/107. -/
theorem cell17_arrivals :
    iter 196 491768803090 = 1 ∧ iter 107 4425919227809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491768803090 ↔ P 4425919227809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 491768803090 ≠ iter k 4425919227809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3256: u = 93347 + 3256*524288 = 1707175075, B = 983332843282, arrivals 197/159. -/
theorem cell18_arrivals :
    iter 197 983332843282 = 1 ∧ iter 159 8849995589537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983332843282 ↔ P 8849995589537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 983332843282 = iter 196 8849995589537 := by
  decide +kernel
/-- Cell 28 at j = 3256: u = 409824419 + 3256*452984832 = 1475328437411, B = 849789179948818, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 849789179948818 = 1 ∧ iter 164 7648102619539361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849789179948818 ↔ P 7648102619539361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 237388259. -/
theorem cell28_meet : iter 82 849789179948818 = iter 82 7648102619539361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3256: [1, 4, 6, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7502482 ≠ iter k 67522337 ∧
    iter k 60025618 ≠ iter k 540230561 ∧
    iter k 240115474 ≠ iter k 2161039265 ∧
    iter k 3841027858 ≠ iter k 34569250721 ∧
    iter k 61461524242 ≠ iter k 553153718177 ∧
    iter k 491768803090 ≠ iter k 4425919227809 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3256
