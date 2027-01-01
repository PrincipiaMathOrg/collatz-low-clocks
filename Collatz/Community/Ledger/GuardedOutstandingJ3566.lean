set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3566.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3566, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3566 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3566.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3566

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










/-- Cell 0 at j = 3566: u = 0 + 3566*2 = 7132, B = 4108114, arrivals 76/130. -/
theorem cell0_arrivals :
    iter 76 4108114 = 1 ∧ iter 130 36973025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4108114 ↔ P 36973025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4108114 = iter 129 36973025 := by
  decide +kernel
/-- Cell 1 at j = 3566: u = 1 + 3566*4 = 14265, B = 8216722, arrivals 77/74. -/
theorem cell1_arrivals :
    iter 77 8216722 = 1 ∧ iter 74 73950497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8216722 ↔ P 73950497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8216722 ≠ iter k 73950497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3566: u = 7 + 3566*8 = 28535, B = 16436242, arrivals 151/94. -/
theorem cell2_arrivals :
    iter 151 16436242 = 1 ∧ iter 94 147926177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16436242 ↔ P 147926177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16436242 ≠ iter k 147926177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3566: u = 11 + 3566*16 = 57067, B = 32870674, arrivals 179/114. -/
theorem cell3_arrivals :
    iter 179 32870674 = 1 ∧ iter 114 295836065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32870674 ↔ P 295836065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32870674 ≠ iter k 295836065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3566: u = 19 + 3566*32 = 114131, B = 65739538, arrivals 80/96. -/
theorem cell4_arrivals :
    iter 80 65739538 = 1 ∧ iter 96 591655841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65739538 ↔ P 591655841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 65739538 = iter 95 591655841 := by
  decide +kernel
/-- Cell 5 at j = 3566: u = 3 + 3566*64 = 228227, B = 131458834, arrivals 162/146. -/
theorem cell5_arrivals :
    iter 162 131458834 = 1 ∧ iter 146 1183129505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131458834 ↔ P 1183129505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 131458834 = iter 161 1183129505 := by
  decide +kernel
/-- Cell 6 at j = 3566: u = 99 + 3566*128 = 456547, B = 262971154, arrivals 147/98. -/
theorem cell6_arrivals :
    iter 147 262971154 = 1 ∧ iter 98 2366740385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262971154 ↔ P 2366740385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 262971154 ≠ iter k 2366740385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3566: u = 35 + 3566*256 = 912931, B = 525848338, arrivals 156/110. -/
theorem cell7_arrivals :
    iter 156 525848338 = 1 ∧ iter 110 4732635041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525848338 ↔ P 4732635041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 525848338 = iter 155 4732635041 := by
  decide +kernel
/-- Cell 8 at j = 3566: u = 419 + 3566*512 = 1826211, B = 1051897618, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1051897618 = 1 ∧ iter 100 9467078561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051897618 ↔ P 9467078561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 118472105. -/
theorem cell8_meet : iter 19 1051897618 = iter 19 9467078561 := by
  decide +kernel
/-- Cell 9 at j = 3566: u = 675 + 3566*1024 = 3652259, B = 2103701266, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2103701266 = 1 ∧ iter 120 18933311393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2103701266 ↔ P 18933311393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 84338192. -/
theorem cell9_meet : iter 30 2103701266 = iter 30 18933311393 := by
  decide +kernel
/-- Cell 10 at j = 3566: u = 163 + 3566*2048 = 7303331, B = 4206718738, arrivals 140/135. -/
theorem cell10_arrivals :
    iter 140 4206718738 = 1 ∧ iter 135 37860468641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4206718738 ↔ P 37860468641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4206718738 ≠ iter k 37860468641 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3566: u = 1187 + 3566*4096 = 14607523, B = 8413933330, arrivals 87/136. -/
theorem cell11_arrivals :
    iter 87 8413933330 = 1 ∧ iter 136 75725399969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8413933330 ↔ P 75725399969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8413933330 ≠ iter k 75725399969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3566: u = 7331 + 3566*8192 = 29220003, B = 16830721810, arrivals 123/234. -/
theorem cell12_arrivals :
    iter 123 16830721810 = 1 ∧ iter 234 151476496289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16830721810 ↔ P 151476496289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16830721810 ≠ iter k 151476496289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3566: u = 3235 + 3566*16384 = 58428579, B = 33654861586, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 33654861586 = 1 ∧ iter 138 302893754273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33654861586 ↔ P 302893754273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 101, value 2315729. -/
theorem cell13_meet : iter 101 33654861586 = iter 101 302893754273 := by
  decide +kernel
/-- Cell 14 at j = 3566: u = 11427 + 3566*32768 = 116862115, B = 67312578322, arrivals 106/139. -/
theorem cell14_arrivals :
    iter 106 67312578322 = 1 ∧ iter 139 605813204897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67312578322 ↔ P 605813204897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67312578322 ≠ iter k 605813204897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3566: u = 27811 + 3566*131072 = 467430563, B = 269240004370, arrivals 173/141. -/
theorem cell16_arrivals :
    iter 173 269240004370 = 1 ∧ iter 141 2423160039329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269240004370 ↔ P 2423160039329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 269240004370 = iter 172 2423160039329 := by
  decide +kernel
/-- Cell 17 at j = 3566: u = 224419 + 3566*262144 = 935029923, B = 538577235730, arrivals 166/212. -/
theorem cell17_arrivals :
    iter 166 538577235730 = 1 ∧ iter 212 4847195121569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538577235730 ↔ P 4847195121569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 538577235730 = iter 211 4847195121569 := by
  decide +kernel
/-- Cell 18 at j = 3566: u = 93347 + 3566*524288 = 1869704355, B = 1076949708562, arrivals 175/143. -/
theorem cell18_arrivals :
    iter 175 1076949708562 = 1 ∧ iter 143 9692547377057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076949708562 ↔ P 9692547377057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1076949708562 = iter 174 9692547377057 := by
  decide +kernel
/-- Cell 28 at j = 3566: u = 409824419 + 3566*452984832 = 1615753735331, B = 930674151550738, arrivals 329/210. -/
theorem cell28_arrivals :
    iter 329 930674151550738 = 1 ∧ iter 210 8376067363956641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930674151550738 ↔ P 8376067363956641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 930674151550738 ≠ iter k 8376067363956641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3566: [1, 2, 3, 6, 10, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8216722 ≠ iter k 73950497 ∧
    iter k 16436242 ≠ iter k 147926177 ∧
    iter k 32870674 ≠ iter k 295836065 ∧
    iter k 262971154 ≠ iter k 2366740385 ∧
    iter k 4206718738 ≠ iter k 37860468641 ∧
    iter k 8413933330 ≠ iter k 75725399969 ∧
    iter k 16830721810 ≠ iter k 151476496289 ∧
    iter k 67312578322 ≠ iter k 605813204897 ∧
    iter k 930674151550738 ≠ iter k 8376067363956641 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3566
