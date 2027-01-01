set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3668.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3668, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3668 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3668.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3668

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










/-- Cell 0 at j = 3668: u = 0 + 3668*2 = 7336, B = 4225618, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4225618 = 1 ∧ iter 103 38030561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4225618 ↔ P 38030561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 190583. -/
theorem cell0_meet : iter 33 4225618 = iter 33 38030561 := by
  decide +kernel
/-- Cell 1 at j = 3668: u = 1 + 3668*4 = 14673, B = 8451730, arrivals 74/120. -/
theorem cell1_arrivals :
    iter 74 8451730 = 1 ∧ iter 120 76065569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8451730 ↔ P 76065569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8451730 = iter 119 76065569 := by
  decide +kernel
/-- Cell 2 at j = 3668: u = 7 + 3668*8 = 29351, B = 16906258, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 16906258 = 1 ∧ iter 121 152156321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16906258 ↔ P 152156321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 1204940. -/
theorem cell2_meet : iter 26 16906258 = iter 26 152156321 := by
  decide +kernel
/-- Cell 3 at j = 3668: u = 11 + 3668*16 = 58699, B = 33810706, arrivals 255/114. -/
theorem cell3_arrivals :
    iter 255 33810706 = 1 ∧ iter 114 304296353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33810706 ↔ P 304296353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33810706 ≠ iter k 304296353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3668: u = 19 + 3668*32 = 117395, B = 67619602, arrivals 115/107. -/
theorem cell4_arrivals :
    iter 115 67619602 = 1 ∧ iter 107 608576417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67619602 ↔ P 608576417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 67619602 = iter 114 608576417 := by
  decide +kernel
/-- Cell 5 at j = 3668: u = 3 + 3668*64 = 234755, B = 135218962, arrivals 92/108. -/
theorem cell5_arrivals :
    iter 92 135218962 = 1 ∧ iter 108 1216970657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135218962 ↔ P 1216970657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 135218962 = iter 107 1216970657 := by
  decide +kernel
/-- Cell 6 at j = 3668: u = 99 + 3668*128 = 469603, B = 270491410, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 270491410 = 1 ∧ iter 109 2434422689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270491410 ↔ P 2434422689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 32204. -/
theorem cell6_meet : iter 59 270491410 = iter 59 2434422689 := by
  decide +kernel
/-- Cell 7 at j = 3668: u = 35 + 3668*256 = 939043, B = 540888850, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 540888850 = 1 ∧ iter 110 4867999649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540888850 ↔ P 4867999649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54149960. -/
theorem cell7_meet : iter 16 540888850 = iter 16 4867999649 := by
  decide +kernel
/-- Cell 8 at j = 3668: u = 419 + 3668*512 = 1878435, B = 1081978642, arrivals 127/119. -/
theorem cell8_arrivals :
    iter 127 1081978642 = 1 ∧ iter 119 9737807777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081978642 ↔ P 9737807777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1081978642 = iter 126 9737807777 := by
  decide +kernel
/-- Cell 9 at j = 3668: u = 675 + 3668*1024 = 3756707, B = 2163863314, arrivals 112/128. -/
theorem cell9_arrivals :
    iter 112 2163863314 = 1 ∧ iter 128 19474769825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2163863314 ↔ P 19474769825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2163863314 = iter 127 19474769825 := by
  decide +kernel
/-- Cell 10 at j = 3668: u = 163 + 3668*2048 = 7512227, B = 4327042834, arrivals 129/186. -/
theorem cell10_arrivals :
    iter 129 4327042834 = 1 ∧ iter 186 38943385505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4327042834 ↔ P 38943385505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4327042834 ≠ iter k 38943385505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3668: u = 1187 + 3668*4096 = 15025315, B = 8654581522, arrivals 98/168. -/
theorem cell11_arrivals :
    iter 98 8654581522 = 1 ∧ iter 168 77891233697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8654581522 ↔ P 77891233697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8654581522 = iter 167 77891233697 := by
  decide +kernel
/-- Cell 12 at j = 3668: u = 7331 + 3668*8192 = 30055587, B = 17312018194, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 17312018194 = 1 ∧ iter 123 155808163745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17312018194 ↔ P 155808163745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 7256. -/
theorem cell12_meet : iter 83 17312018194 = iter 83 155808163745 := by
  decide +kernel
/-- Cell 13 at j = 3668: u = 3235 + 3668*16384 = 60099747, B = 34617454354, arrivals 154/170. -/
theorem cell13_arrivals :
    iter 154 34617454354 = 1 ∧ iter 170 311557089185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34617454354 ↔ P 311557089185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 34617454354 = iter 169 311557089185 := by
  decide +kernel
/-- Cell 14 at j = 3668: u = 11427 + 3668*32768 = 120204451, B = 69237763858, arrivals 133/171. -/
theorem cell14_arrivals :
    iter 133 69237763858 = 1 ∧ iter 171 623139874721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69237763858 ↔ P 623139874721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 69237763858 = iter 170 623139874721 := by
  decide +kernel
/-- Cell 16 at j = 3668: u = 27811 + 3668*131072 = 480799907, B = 276940746514, arrivals 230/103. -/
theorem cell16_arrivals :
    iter 230 276940746514 = 1 ∧ iter 103 2492466718625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276940746514 ↔ P 2492466718625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276940746514 ≠ iter k 2492466718625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3668: u = 224419 + 3668*262144 = 961768611, B = 553978720018, arrivals 128/120. -/
theorem cell17_arrivals :
    iter 128 553978720018 = 1 ∧ iter 120 4985808480161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553978720018 ↔ P 4985808480161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 127, value 2. -/
theorem cell17_meet : iter 127 553978720018 = iter 127 4985808480161 := by
  decide +kernel
/-- Cell 18 at j = 3668: u = 93347 + 3668*524288 = 1923181731, B = 1107752677138, arrivals 232/105. -/
theorem cell18_arrivals :
    iter 232 1107752677138 = 1 ∧ iter 105 9969774094241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107752677138 ↔ P 9969774094241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1107752677138 ≠ iter k 9969774094241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3668: u = 409824419 + 3668*452984832 = 1661958188195, B = 957287916400402, arrivals 164/229. -/
theorem cell28_arrivals :
    iter 164 957287916400402 = 1 ∧ iter 229 8615591247603617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957287916400402 ↔ P 8615591247603617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 957287916400402 ≠ iter k 8615591247603617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3668: [3, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33810706 ≠ iter k 304296353 ∧
    iter k 4327042834 ≠ iter k 38943385505 ∧
    iter k 276940746514 ≠ iter k 2492466718625 ∧
    iter k 1107752677138 ≠ iter k 9969774094241 ∧
    iter k 957287916400402 ≠ iter k 8615591247603617 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3668
