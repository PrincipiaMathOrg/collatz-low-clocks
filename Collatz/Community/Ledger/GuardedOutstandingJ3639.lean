set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3639.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3639, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3639 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3639.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3639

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










/-- Cell 0 at j = 3639: u = 0 + 3639*2 = 7278, B = 4192210, arrivals 92/130. -/
theorem cell0_arrivals :
    iter 92 4192210 = 1 ∧ iter 130 37729889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4192210 ↔ P 37729889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4192210 = iter 129 37729889 := by
  decide +kernel
/-- Cell 1 at j = 3639: u = 1 + 3639*4 = 14557, B = 8384914, arrivals 93/196. -/
theorem cell1_arrivals :
    iter 93 8384914 = 1 ∧ iter 196 75464225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8384914 ↔ P 75464225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8384914 ≠ iter k 75464225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3639: u = 7 + 3639*8 = 29119, B = 16772626, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 16772626 = 1 ∧ iter 113 150953633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16772626 ↔ P 150953633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 9077690. -/
theorem cell2_meet : iter 31 16772626 = iter 31 150953633 := by
  decide +kernel
/-- Cell 3 at j = 3639: u = 11 + 3639*16 = 58235, B = 33543442, arrivals 160/179. -/
theorem cell3_arrivals :
    iter 160 33543442 = 1 ∧ iter 179 301890977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33543442 ↔ P 301890977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33543442 ≠ iter k 301890977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3639: u = 19 + 3639*32 = 116467, B = 67085074, arrivals 61/180. -/
theorem cell4_arrivals :
    iter 61 67085074 = 1 ∧ iter 180 603765665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67085074 ↔ P 603765665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67085074 ≠ iter k 603765665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3639: u = 3 + 3639*64 = 232899, B = 134149906, arrivals 208/181. -/
theorem cell5_arrivals :
    iter 208 134149906 = 1 ∧ iter 181 1207349153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134149906 ↔ P 1207349153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134149906 ≠ iter k 1207349153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3639: u = 99 + 3639*128 = 465891, B = 268353298, arrivals 117/266. -/
theorem cell6_arrivals :
    iter 117 268353298 = 1 ∧ iter 266 2415179681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268353298 ↔ P 2415179681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 268353298 ≠ iter k 2415179681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3639: u = 35 + 3639*256 = 931619, B = 536612626, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 536612626 = 1 ∧ iter 99 4829513633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536612626 ↔ P 4829513633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 9075800. -/
theorem cell7_meet : iter 36 536612626 = iter 36 4829513633 := by
  decide +kernel
/-- Cell 8 at j = 3639: u = 419 + 3639*512 = 1863587, B = 1073426194, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1073426194 = 1 ∧ iter 127 9660835745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073426194 ↔ P 9660835745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 34002227. -/
theorem cell8_meet : iter 24 1073426194 = iter 24 9660835745 := by
  decide +kernel
/-- Cell 9 at j = 3639: u = 675 + 3639*1024 = 3727011, B = 2146758418, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2146758418 = 1 ∧ iter 185 19320825761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2146758418 ↔ P 19320825761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 22667159. -/
theorem cell9_meet : iter 24 2146758418 = iter 24 19320825761 := by
  decide +kernel
/-- Cell 10 at j = 3639: u = 163 + 3639*2048 = 7452835, B = 4292833042, arrivals 102/167. -/
theorem cell10_arrivals :
    iter 102 4292833042 = 1 ∧ iter 167 38635497377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4292833042 ↔ P 38635497377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4292833042 ≠ iter k 38635497377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3639: u = 1187 + 3639*4096 = 14906531, B = 8586161938, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8586161938 = 1 ∧ iter 187 77275457441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8586161938 ↔ P 77275457441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 100, value 1622. -/
theorem cell11_meet : iter 100 8586161938 = iter 100 77275457441 := by
  decide +kernel
/-- Cell 12 at j = 3639: u = 7331 + 3639*8192 = 29818019, B = 17175179026, arrivals 161/123. -/
theorem cell12_arrivals :
    iter 161 17175179026 = 1 ∧ iter 123 154576611233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17175179026 ↔ P 154576611233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 17175179026 = iter 160 154576611233 := by
  decide +kernel
/-- Cell 13 at j = 3639: u = 3235 + 3639*16384 = 59624611, B = 34343776018, arrivals 132/184. -/
theorem cell13_arrivals :
    iter 132 34343776018 = 1 ∧ iter 184 309093984161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34343776018 ↔ P 309093984161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 34343776018 = iter 183 309093984161 := by
  decide +kernel
/-- Cell 14 at j = 3639: u = 11427 + 3639*32768 = 119254179, B = 68690407186, arrivals 171/209. -/
theorem cell14_arrivals :
    iter 171 68690407186 = 1 ∧ iter 209 618213664673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68690407186 ↔ P 618213664673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 68690407186 = iter 208 618213664673 := by
  decide +kernel
/-- Cell 16 at j = 3639: u = 27811 + 3639*131072 = 476998819, B = 274751319826, arrivals 108/135. -/
theorem cell16_arrivals :
    iter 108 274751319826 = 1 ∧ iter 135 2472761878433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274751319826 ↔ P 2472761878433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 274751319826 ≠ iter k 2472761878433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3639: u = 224419 + 3639*262144 = 954166435, B = 549599866642, arrivals 128/193. -/
theorem cell17_arrivals :
    iter 128 549599866642 = 1 ∧ iter 193 4946398799777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549599866642 ↔ P 4946398799777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 549599866642 ≠ iter k 4946398799777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3639: u = 93347 + 3639*524288 = 1907977379, B = 1098994970386, arrivals 140/213. -/
theorem cell18_arrivals :
    iter 140 1098994970386 = 1 ∧ iter 213 9890954733473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098994970386 ↔ P 9890954733473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1098994970386 ≠ iter k 9890954733473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3639: u = 409824419 + 3639*452984832 = 1648821628067, B = 949721257766674, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 949721257766674 = 1 ∧ iter 264 8547491319900065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949721257766674 ↔ P 8547491319900065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 113068804871. -/
theorem cell28_meet : iter 59 949721257766674 = iter 59 8547491319900065 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3639: [1, 3, 4, 5, 6, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8384914 ≠ iter k 75464225 ∧
    iter k 33543442 ≠ iter k 301890977 ∧
    iter k 67085074 ≠ iter k 603765665 ∧
    iter k 134149906 ≠ iter k 1207349153 ∧
    iter k 268353298 ≠ iter k 2415179681 ∧
    iter k 4292833042 ≠ iter k 38635497377 ∧
    iter k 274751319826 ≠ iter k 2472761878433 ∧
    iter k 549599866642 ≠ iter k 4946398799777 ∧
    iter k 1098994970386 ≠ iter k 9890954733473 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3639
