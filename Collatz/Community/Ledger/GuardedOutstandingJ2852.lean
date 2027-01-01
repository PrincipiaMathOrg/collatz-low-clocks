set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2852.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2852, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2852 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2852.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2852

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










/-- Cell 0 at j = 2852: u = 0 + 2852*2 = 5704, B = 3285586, arrivals 60/112. -/
theorem cell0_arrivals :
    iter 60 3285586 = 1 ∧ iter 112 29570273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3285586 ↔ P 29570273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 3285586 = iter 111 29570273 := by
  decide +kernel
/-- Cell 1 at j = 2852: u = 1 + 2852*4 = 11409, B = 6571666, arrivals 61/129. -/
theorem cell1_arrivals :
    iter 61 6571666 = 1 ∧ iter 129 59144993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6571666 ↔ P 59144993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6571666 = iter 128 59144993 := by
  decide +kernel
/-- Cell 2 at j = 2852: u = 7 + 2852*8 = 22823, B = 13146130, arrivals 268/73. -/
theorem cell2_arrivals :
    iter 268 13146130 = 1 ∧ iter 73 118315169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13146130 ↔ P 118315169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13146130 ≠ iter k 118315169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2852: u = 11 + 2852*16 = 45643, B = 26290450, arrivals 204/131. -/
theorem cell3_arrivals :
    iter 204 26290450 = 1 ∧ iter 131 236614049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26290450 ↔ P 236614049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26290450 ≠ iter k 236614049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2852: u = 19 + 2852*32 = 91283, B = 52579090, arrivals 132/102. -/
theorem cell4_arrivals :
    iter 132 52579090 = 1 ∧ iter 102 473211809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52579090 ↔ P 473211809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 52579090 = iter 131 473211809 := by
  decide +kernel
/-- Cell 5 at j = 2852: u = 3 + 2852*64 = 182531, B = 105137938, arrivals 133/179. -/
theorem cell5_arrivals :
    iter 133 105137938 = 1 ∧ iter 179 946241441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105137938 ↔ P 946241441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 105137938 = iter 178 946241441 := by
  decide +kernel
/-- Cell 6 at j = 2852: u = 99 + 2852*128 = 365155, B = 210329362, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 210329362 = 1 ∧ iter 104 1892964257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210329362 ↔ P 1892964257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 70, value 26741. -/
theorem cell6_meet : iter 70 210329362 = iter 70 1892964257 := by
  decide +kernel
/-- Cell 7 at j = 2852: u = 35 + 2852*256 = 730147, B = 420564754, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 420564754 = 1 ∧ iter 135 3785082785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420564754 ↔ P 3785082785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42103964. -/
theorem cell7_meet : iter 16 420564754 = iter 16 3785082785 := by
  decide +kernel
/-- Cell 8 at j = 2852: u = 419 + 2852*512 = 1460643, B = 841330450, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 841330450 = 1 ∧ iter 136 7571974049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841330450 ↔ P 7571974049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 4996928. -/
theorem cell8_meet : iter 28 841330450 = iter 28 7571974049 := by
  decide +kernel
/-- Cell 9 at j = 2852: u = 675 + 2852*1024 = 2921123, B = 1682566930, arrivals 137/275. -/
theorem cell9_arrivals :
    iter 137 1682566930 = 1 ∧ iter 275 15143102369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1682566930 ↔ P 15143102369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 274, value 2. -/
theorem cell9_meet : iter 274 1682566930 = iter 274 15143102369 := by
  decide +kernel
/-- Cell 10 at j = 2852: u = 163 + 2852*2048 = 5841059, B = 3364450066, arrivals 138/138. -/
theorem cell10_arrivals :
    iter 138 3364450066 = 1 ∧ iter 138 30280050593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3364450066 ↔ P 30280050593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 911. -/
theorem cell10_meet : iter 109 3364450066 = iter 109 30280050593 := by
  decide +kernel
/-- Cell 11 at j = 2852: u = 1187 + 2852*4096 = 11682979, B = 6729395986, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6729395986 = 1 ∧ iter 139 60564563873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6729395986 ↔ P 60564563873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 106581359. -/
theorem cell11_meet : iter 25 6729395986 = iter 25 60564563873 := by
  decide +kernel
/-- Cell 12 at j = 2852: u = 7331 + 2852*8192 = 23370915, B = 13461647122, arrivals 83/178. -/
theorem cell12_arrivals :
    iter 83 13461647122 = 1 ∧ iter 178 121154824097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13461647122 ↔ P 121154824097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13461647122 ≠ iter k 121154824097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2852: u = 3235 + 2852*16384 = 46730403, B = 26916712210, arrivals 141/187. -/
theorem cell13_arrivals :
    iter 141 26916712210 = 1 ∧ iter 187 242250409889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26916712210 ↔ P 242250409889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 26916712210 = iter 186 242250409889 := by
  decide +kernel
/-- Cell 14 at j = 2852: u = 11427 + 2852*32768 = 93465763, B = 53836279570, arrivals 210/215. -/
theorem cell14_arrivals :
    iter 210 53836279570 = 1 ∧ iter 215 484526516129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53836279570 ↔ P 484526516129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53836279570 ≠ iter k 484526516129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2852: u = 27811 + 2852*131072 = 373845155, B = 215334809362, arrivals 190/133. -/
theorem cell16_arrivals :
    iter 190 215334809362 = 1 ∧ iter 133 1938013284257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215334809362 ↔ P 1938013284257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 215334809362 ≠ iter k 1938013284257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2852: u = 224419 + 2852*262144 = 747859107, B = 430766845714, arrivals 88/115. -/
theorem cell17_arrivals :
    iter 88 430766845714 = 1 ∧ iter 115 3876901611425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430766845714 ↔ P 3876901611425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 430766845714 ≠ iter k 3876901611425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2852: u = 93347 + 2852*524288 = 1495362723, B = 861328928530, arrivals 130/116. -/
theorem cell18_arrivals :
    iter 130 861328928530 = 1 ∧ iter 116 7751960356769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861328928530 ↔ P 7751960356769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 129, value 2. -/
theorem cell18_meet : iter 129 861328928530 = iter 129 7751960356769 := by
  decide +kernel
/-- Cell 28 at j = 2852: u = 409824419 + 2852*452984832 = 1292322565283, B = 744377797603090, arrivals 189/219. -/
theorem cell28_arrivals :
    iter 189 744377797603090 = 1 ∧ iter 219 6699400178427809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744377797603090 ↔ P 6699400178427809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 2. -/
theorem cell28_meet : iter 218 744377797603090 = iter 218 6699400178427809 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2852: [2, 3, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13146130 ≠ iter k 118315169 ∧
    iter k 26290450 ≠ iter k 236614049 ∧
    iter k 13461647122 ≠ iter k 121154824097 ∧
    iter k 53836279570 ≠ iter k 484526516129 ∧
    iter k 215334809362 ≠ iter k 1938013284257 ∧
    iter k 430766845714 ≠ iter k 3876901611425 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2852
