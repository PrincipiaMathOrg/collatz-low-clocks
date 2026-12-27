set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2623.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2623, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2623 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2623.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2623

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










/-- Cell 0 at j = 2623: u = 0 + 2623*2 = 5246, B = 3021778, arrivals 128/128. -/
theorem cell0_arrivals :
    iter 128 3021778 = 1 ∧ iter 128 27196001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3021778 ↔ P 27196001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 209. -/
theorem cell0_meet : iter 101 3021778 = iter 101 27196001 := by
  decide +kernel
/-- Cell 1 at j = 2623: u = 1 + 2623*4 = 10493, B = 6044050, arrivals 64/129. -/
theorem cell1_arrivals :
    iter 64 6044050 = 1 ∧ iter 129 54396449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6044050 ↔ P 54396449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6044050 ≠ iter k 54396449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2623: u = 7 + 2623*8 = 20991, B = 12090898, arrivals 103/92. -/
theorem cell2_arrivals :
    iter 103 12090898 = 1 ∧ iter 92 108818081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12090898 ↔ P 108818081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12090898 ≠ iter k 108818081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2623: u = 11 + 2623*16 = 41979, B = 24179986, arrivals 66/169. -/
theorem cell3_arrivals :
    iter 66 24179986 = 1 ∧ iter 169 217619873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24179986 ↔ P 217619873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24179986 ≠ iter k 217619873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2623: u = 19 + 2623*32 = 83955, B = 48358162, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 48358162 = 1 ∧ iter 132 435223457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48358162 ↔ P 435223457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 209. -/
theorem cell4_meet : iter 105 48358162 = iter 105 435223457 := by
  decide +kernel
/-- Cell 5 at j = 2623: u = 3 + 2623*64 = 167875, B = 96696082, arrivals 171/71. -/
theorem cell5_arrivals :
    iter 171 96696082 = 1 ∧ iter 71 870264737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96696082 ↔ P 870264737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 96696082 = iter 170 870264737 := by
  decide +kernel
/-- Cell 6 at j = 2623: u = 99 + 2623*128 = 335843, B = 193445650, arrivals 118/96. -/
theorem cell6_arrivals :
    iter 118 193445650 = 1 ∧ iter 96 1741010849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193445650 ↔ P 1741010849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 193445650 = iter 117 1741010849 := by
  decide +kernel
/-- Cell 7 at j = 2623: u = 35 + 2623*256 = 671523, B = 386797330, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 386797330 = 1 ∧ iter 135 3481175969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386797330 ↔ P 3481175969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 87127670. -/
theorem cell7_meet : iter 18 386797330 = iter 18 3481175969 := by
  decide +kernel
/-- Cell 8 at j = 2623: u = 419 + 2623*512 = 1343395, B = 773795602, arrivals 136/147. -/
theorem cell8_arrivals :
    iter 136 773795602 = 1 ∧ iter 147 6964160417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773795602 ↔ P 6964160417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 773795602 ≠ iter k 6964160417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2623: u = 675 + 2623*1024 = 2686627, B = 1547497234, arrivals 148/156. -/
theorem cell9_arrivals :
    iter 148 1547497234 = 1 ∧ iter 156 13927475105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1547497234 ↔ P 13927475105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1547497234 = iter 155 13927475105 := by
  decide +kernel
/-- Cell 10 at j = 2623: u = 163 + 2623*2048 = 5372067, B = 3094310674, arrivals 195/195. -/
theorem cell10_arrivals :
    iter 195 3094310674 = 1 ∧ iter 195 27848796065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3094310674 ↔ P 27848796065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 108, value 44912. -/
theorem cell10_meet : iter 108 3094310674 = iter 108 27848796065 := by
  decide +kernel
/-- Cell 11 at j = 2623: u = 1187 + 2623*4096 = 10744995, B = 6189117202, arrivals 177/139. -/
theorem cell11_arrivals :
    iter 177 6189117202 = 1 ∧ iter 139 55702054817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6189117202 ↔ P 55702054817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6189117202 = iter 176 55702054817 := by
  decide +kernel
/-- Cell 12 at j = 2623: u = 7331 + 2623*8192 = 21494947, B = 12381089554, arrivals 151/140. -/
theorem cell12_arrivals :
    iter 151 12381089554 = 1 ∧ iter 140 111429805985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12381089554 ↔ P 111429805985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12381089554 ≠ iter k 111429805985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2623: u = 3235 + 2623*16384 = 42978467, B = 24755597074, arrivals 160/263. -/
theorem cell13_arrivals :
    iter 160 24755597074 = 1 ∧ iter 263 222800373665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24755597074 ↔ P 222800373665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24755597074 ≠ iter k 222800373665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2623: u = 11427 + 2623*32768 = 85961891, B = 49514049298, arrivals 180/180. -/
theorem cell14_arrivals :
    iter 180 49514049298 = 1 ∧ iter 180 445626443681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49514049298 ↔ P 445626443681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 5465. -/
theorem cell14_meet : iter 77 49514049298 = iter 77 445626443681 := by
  decide +kernel
/-- Cell 16 at j = 2623: u = 27811 + 2623*131072 = 343829667, B = 198045888274, arrivals 247/155. -/
theorem cell16_arrivals :
    iter 247 198045888274 = 1 ∧ iter 155 1782412994465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198045888274 ↔ P 1782412994465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 198045888274 = iter 246 1782412994465 := by
  decide +kernel
/-- Cell 17 at j = 2623: u = 224419 + 2623*262144 = 687828131, B = 396189003538, arrivals 118/221. -/
theorem cell17_arrivals :
    iter 118 396189003538 = 1 ∧ iter 221 3565701031841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396189003538 ↔ P 3565701031841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 396189003538 ≠ iter k 3565701031841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2623: u = 93347 + 2623*524288 = 1375300771, B = 792173244178, arrivals 146/165. -/
theorem cell18_arrivals :
    iter 146 792173244178 = 1 ∧ iter 165 7129559197601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792173244178 ↔ P 7129559197601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 792173244178 ≠ iter k 7129559197601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2623: u = 409824419 + 2623*452984832 = 1188589038755, B = 684627286322962, arrivals 311/311. -/
theorem cell28_arrivals :
    iter 311 684627286322962 = 1 ∧ iter 311 6161645576906657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684627286322962 ↔ P 6161645576906657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 6360639329. -/
theorem cell28_meet : iter 50 684627286322962 = iter 50 6161645576906657 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2623: [1, 2, 3, 8, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6044050 ≠ iter k 54396449 ∧
    iter k 12090898 ≠ iter k 108818081 ∧
    iter k 24179986 ≠ iter k 217619873 ∧
    iter k 773795602 ≠ iter k 6964160417 ∧
    iter k 12381089554 ≠ iter k 111429805985 ∧
    iter k 24755597074 ≠ iter k 222800373665 ∧
    iter k 396189003538 ≠ iter k 3565701031841 ∧
    iter k 792173244178 ≠ iter k 7129559197601 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2623
