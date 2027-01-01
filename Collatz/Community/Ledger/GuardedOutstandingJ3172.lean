set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3172.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3172, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3172 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3172.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3172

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










/-- Cell 0 at j = 3172: u = 0 + 3172*2 = 6344, B = 3654226, arrivals 95/128. -/
theorem cell0_arrivals :
    iter 95 3654226 = 1 ∧ iter 128 32888033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3654226 ↔ P 32888033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3654226 ≠ iter k 32888033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3172: u = 1 + 3172*4 = 12689, B = 7308946, arrivals 107/145. -/
theorem cell1_arrivals :
    iter 107 7308946 = 1 ∧ iter 145 65780513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7308946 ↔ P 65780513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 7308946 = iter 144 65780513 := by
  decide +kernel
/-- Cell 2 at j = 3172: u = 7 + 3172*8 = 25383, B = 14620690, arrivals 100/130. -/
theorem cell2_arrivals :
    iter 100 14620690 = 1 ∧ iter 130 131586209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14620690 ↔ P 131586209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 14620690 = iter 129 131586209 := by
  decide +kernel
/-- Cell 3 at j = 3172: u = 11 + 3172*16 = 50763, B = 29239570, arrivals 174/101. -/
theorem cell3_arrivals :
    iter 174 29239570 = 1 ∧ iter 101 263156129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29239570 ↔ P 263156129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29239570 ≠ iter k 263156129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3172: u = 19 + 3172*32 = 101523, B = 58477330, arrivals 102/175. -/
theorem cell4_arrivals :
    iter 102 58477330 = 1 ∧ iter 175 526295969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58477330 ↔ P 526295969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58477330 ≠ iter k 526295969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3172: u = 3 + 3172*64 = 203011, B = 116934418, arrivals 165/133. -/
theorem cell5_arrivals :
    iter 165 116934418 = 1 ∧ iter 133 1052409761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116934418 ↔ P 1052409761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 116934418 = iter 164 1052409761 := by
  decide +kernel
/-- Cell 6 at j = 3172: u = 99 + 3172*128 = 406115, B = 233922322, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 233922322 = 1 ∧ iter 104 2105300897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233922322 ↔ P 2105300897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 9378038. -/
theorem cell6_meet : iter 30 233922322 = iter 30 2105300897 := by
  decide +kernel
/-- Cell 7 at j = 3172: u = 35 + 3172*256 = 812067, B = 467750674, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 467750674 = 1 ∧ iter 132 4209756065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467750674 ↔ P 4209756065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46827884. -/
theorem cell7_meet : iter 16 467750674 = iter 16 4209756065 := by
  decide +kernel
/-- Cell 8 at j = 3172: u = 419 + 3172*512 = 1624483, B = 935702290, arrivals 106/136. -/
theorem cell8_arrivals :
    iter 106 935702290 = 1 ∧ iter 136 8421320609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935702290 ↔ P 8421320609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 935702290 = iter 135 8421320609 := by
  decide +kernel
/-- Cell 9 at j = 3172: u = 675 + 3172*1024 = 3248803, B = 1871310610, arrivals 107/137. -/
theorem cell9_arrivals :
    iter 107 1871310610 = 1 ∧ iter 137 16841795489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1871310610 ↔ P 16841795489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1871310610 = iter 136 16841795489 := by
  decide +kernel
/-- Cell 10 at j = 3172: u = 163 + 3172*2048 = 6496419, B = 3741937426, arrivals 227/135. -/
theorem cell10_arrivals :
    iter 227 3741937426 = 1 ∧ iter 135 33677436833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3741937426 ↔ P 33677436833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3741937426 = iter 226 33677436833 := by
  decide +kernel
/-- Cell 11 at j = 3172: u = 1187 + 3172*4096 = 12993699, B = 7484370706, arrivals 139/106. -/
theorem cell11_arrivals :
    iter 139 7484370706 = 1 ∧ iter 106 67359336353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7484370706 ↔ P 67359336353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7484370706 ≠ iter k 67359336353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3172: u = 7331 + 3172*8192 = 25992355, B = 14971596562, arrivals 164/140. -/
theorem cell12_arrivals :
    iter 164 14971596562 = 1 ∧ iter 140 134744369057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14971596562 ↔ P 134744369057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14971596562 = iter 163 134744369057 := by
  decide +kernel
/-- Cell 13 at j = 3172: u = 3235 + 3172*16384 = 51973283, B = 29936611090, arrivals 184/230. -/
theorem cell13_arrivals :
    iter 184 29936611090 = 1 ∧ iter 230 269429499809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29936611090 ↔ P 269429499809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 29936611090 = iter 229 269429499809 := by
  decide +kernel
/-- Cell 14 at j = 3172: u = 11427 + 3172*32768 = 103951523, B = 59876077330, arrivals 204/242. -/
theorem cell14_arrivals :
    iter 204 59876077330 = 1 ∧ iter 242 538884695969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59876077330 ↔ P 538884695969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 59876077330 = iter 241 538884695969 := by
  decide +kernel
/-- Cell 16 at j = 3172: u = 27811 + 3172*131072 = 415788195, B = 239494000402, arrivals 130/187. -/
theorem cell16_arrivals :
    iter 130 239494000402 = 1 ∧ iter 187 2155446003617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239494000402 ↔ P 2155446003617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 239494000402 ≠ iter k 2155446003617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3172: u = 224419 + 3172*262144 = 831745187, B = 479085227794, arrivals 131/96. -/
theorem cell17_arrivals :
    iter 131 479085227794 = 1 ∧ iter 96 4311767050145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479085227794 ↔ P 4311767050145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 479085227794 ≠ iter k 4311767050145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3172: u = 93347 + 3172*524288 = 1663134883, B = 957965692690, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 957965692690 = 1 ∧ iter 143 8621691234209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957965692690 ↔ P 8621691234209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 36, value 200027144. -/
theorem cell18_meet : iter 36 957965692690 = iter 36 8621691234209 := by
  decide +kernel
/-- Cell 28 at j = 3172: u = 409824419 + 3172*452984832 = 1437277711523, B = 827871961837330, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 827871961837330 = 1 ∧ iter 213 7450847656535969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827871961837330 ↔ P 7450847656535969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 91, value 329282597. -/
theorem cell28_meet : iter 91 827871961837330 = iter 91 7450847656535969 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3172: [0, 3, 4, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3654226 ≠ iter k 32888033 ∧
    iter k 29239570 ≠ iter k 263156129 ∧
    iter k 58477330 ≠ iter k 526295969 ∧
    iter k 7484370706 ≠ iter k 67359336353 ∧
    iter k 239494000402 ≠ iter k 2155446003617 ∧
    iter k 479085227794 ≠ iter k 4311767050145 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3172
