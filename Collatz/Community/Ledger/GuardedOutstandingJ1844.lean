set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1844.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1844, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1844 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1844.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1844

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










/-- Cell 0 at j = 1844: u = 0 + 1844*2 = 3688, B = 2124370, arrivals 83/72. -/
theorem cell0_arrivals :
    iter 83 2124370 = 1 ∧ iter 72 19119329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2124370 ↔ P 19119329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2124370 ≠ iter k 19119329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1844: u = 1 + 1844*4 = 7377, B = 4249234, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 4249234 = 1 ∧ iter 73 38243105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4249234 ↔ P 38243105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 85178. -/
theorem cell1_meet : iter 31 4249234 = iter 31 38243105 := by
  decide +kernel
/-- Cell 2 at j = 1844: u = 7 + 1844*8 = 14759, B = 8501266, arrivals 93/101. -/
theorem cell2_arrivals :
    iter 93 8501266 = 1 ∧ iter 101 76511393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8501266 ↔ P 76511393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 8501266 = iter 100 76511393 := by
  decide +kernel
/-- Cell 3 at j = 1844: u = 11 + 1844*16 = 29515, B = 17000722, arrivals 121/159. -/
theorem cell3_arrivals :
    iter 121 17000722 = 1 ∧ iter 159 153006497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17000722 ↔ P 153006497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17000722 = iter 158 153006497 := by
  decide +kernel
/-- Cell 4 at j = 1844: u = 19 + 1844*32 = 59027, B = 33999634, arrivals 160/103. -/
theorem cell4_arrivals :
    iter 160 33999634 = 1 ∧ iter 103 305996705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33999634 ↔ P 305996705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33999634 ≠ iter k 305996705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1844: u = 3 + 1844*64 = 118019, B = 67979026, arrivals 96/161. -/
theorem cell5_arrivals :
    iter 96 67979026 = 1 ∧ iter 161 611811233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67979026 ↔ P 611811233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67979026 ≠ iter k 611811233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1844: u = 99 + 1844*128 = 236131, B = 136011538, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 136011538 = 1 ∧ iter 105 1224103841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136011538 ↔ P 1224103841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 344. -/
theorem cell6_meet : iter 82 136011538 = iter 82 1224103841 := by
  decide +kernel
/-- Cell 7 at j = 1844: u = 35 + 1844*256 = 472099, B = 271929106, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 271929106 = 1 ∧ iter 163 2447361953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271929106 ↔ P 2447361953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27223616. -/
theorem cell7_meet : iter 16 271929106 = iter 16 2447361953 := by
  decide +kernel
/-- Cell 8 at j = 1844: u = 419 + 1844*512 = 944547, B = 544059154, arrivals 183/137. -/
theorem cell8_arrivals :
    iter 183 544059154 = 1 ∧ iter 137 4896532385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544059154 ↔ P 4896532385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 544059154 = iter 182 4896532385 := by
  decide +kernel
/-- Cell 9 at j = 1844: u = 675 + 1844*1024 = 1888931, B = 1088024338, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1088024338 = 1 ∧ iter 127 9792219041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088024338 ↔ P 9792219041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 93, value 26291. -/
theorem cell9_meet : iter 93 1088024338 = iter 93 9792219041 := by
  decide +kernel
/-- Cell 10 at j = 1844: u = 163 + 1844*2048 = 3776675, B = 2175364882, arrivals 166/177. -/
theorem cell10_arrivals :
    iter 166 2175364882 = 1 ∧ iter 177 19578283937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2175364882 ↔ P 19578283937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2175364882 ≠ iter k 19578283937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1844: u = 1187 + 1844*4096 = 7554211, B = 4351225618, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4351225618 = 1 ∧ iter 167 39161030561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4351225618 ↔ P 39161030561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 45943652. -/
theorem cell11_meet : iter 24 4351225618 = iter 24 39161030561 := by
  decide +kernel
/-- Cell 12 at j = 1844: u = 7331 + 1844*8192 = 15113379, B = 8705306386, arrivals 111/263. -/
theorem cell12_arrivals :
    iter 111 8705306386 = 1 ∧ iter 263 78347757473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8705306386 ↔ P 78347757473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 262, value 2. -/
theorem cell12_meet : iter 262 8705306386 = iter 262 78347757473 := by
  decide +kernel
/-- Cell 13 at j = 1844: u = 3235 + 1844*16384 = 30215331, B = 17404030738, arrivals 188/150. -/
theorem cell13_arrivals :
    iter 188 17404030738 = 1 ∧ iter 150 156636276641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17404030738 ↔ P 156636276641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 17404030738 = iter 187 156636276641 := by
  decide +kernel
/-- Cell 14 at j = 1844: u = 11427 + 1844*32768 = 60435619, B = 34810916626, arrivals 143/189. -/
theorem cell14_arrivals :
    iter 143 34810916626 = 1 ∧ iter 189 313298249633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34810916626 ↔ P 313298249633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 34810916626 = iter 188 313298249633 := by
  decide +kernel
/-- Cell 16 at j = 1844: u = 27811 + 1844*131072 = 241724579, B = 139233357586, arrivals 153/153. -/
theorem cell16_arrivals :
    iter 153 139233357586 = 1 ∧ iter 153 1253100218273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139233357586 ↔ P 1253100218273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 223781258. -/
theorem cell16_meet : iter 60 139233357586 = iter 60 1253100218273 := by
  decide +kernel
/-- Cell 17 at j = 1844: u = 224419 + 1844*262144 = 483617955, B = 278563942162, arrivals 154/154. -/
theorem cell17_arrivals :
    iter 154 278563942162 = 1 ∧ iter 154 2507075479457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278563942162 ↔ P 2507075479457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 13101968. -/
theorem cell17_meet : iter 54 278563942162 = iter 54 2507075479457 := by
  decide +kernel
/-- Cell 18 at j = 1844: u = 93347 + 1844*524288 = 966880419, B = 556923121426, arrivals 201/147. -/
theorem cell18_arrivals :
    iter 201 556923121426 = 1 ∧ iter 147 5012308092833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556923121426 ↔ P 5012308092833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 556923121426 = iter 200 5012308092833 := by
  decide +kernel
/-- Cell 28 at j = 1844: u = 409824419 + 1844*452984832 = 835713854627, B = 481371180265234, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 481371180265234 = 1 ∧ iter 236 4332340622387105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481371180265234 ↔ P 4332340622387105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 79, value 29045701613. -/
theorem cell28_meet : iter 79 481371180265234 = iter 79 4332340622387105 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1844: [0, 4, 5, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2124370 ≠ iter k 19119329 ∧
    iter k 33999634 ≠ iter k 305996705 ∧
    iter k 67979026 ≠ iter k 611811233 ∧
    iter k 2175364882 ≠ iter k 19578283937 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1844
