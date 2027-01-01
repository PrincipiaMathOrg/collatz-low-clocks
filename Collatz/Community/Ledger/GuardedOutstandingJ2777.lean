set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2777.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2777, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2777 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2777.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2777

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










/-- Cell 0 at j = 2777: u = 0 + 2777*2 = 5554, B = 3199186, arrivals 150/147. -/
theorem cell0_arrivals :
    iter 150 3199186 = 1 ∧ iter 147 28792673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3199186 ↔ P 28792673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3199186 ≠ iter k 28792673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2777: u = 1 + 2777*4 = 11109, B = 6398866, arrivals 129/118. -/
theorem cell1_arrivals :
    iter 129 6398866 = 1 ∧ iter 118 57589793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6398866 ↔ P 57589793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6398866 ≠ iter k 57589793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2777: u = 7 + 2777*8 = 22223, B = 12800530, arrivals 84/241. -/
theorem cell2_arrivals :
    iter 84 12800530 = 1 ∧ iter 241 115204769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12800530 ↔ P 115204769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12800530 ≠ iter k 115204769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2777: u = 11 + 2777*16 = 44443, B = 25599250, arrivals 104/177. -/
theorem cell3_arrivals :
    iter 104 25599250 = 1 ∧ iter 177 230393249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25599250 ↔ P 230393249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25599250 ≠ iter k 230393249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2777: u = 19 + 2777*32 = 88883, B = 51196690, arrivals 113/102. -/
theorem cell4_arrivals :
    iter 113 51196690 = 1 ∧ iter 102 460770209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51196690 ↔ P 460770209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51196690 ≠ iter k 460770209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2777: u = 3 + 2777*64 = 177731, B = 102373138, arrivals 144/152. -/
theorem cell5_arrivals :
    iter 144 102373138 = 1 ∧ iter 152 921358241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102373138 ↔ P 921358241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 102373138 = iter 151 921358241 := by
  decide +kernel
/-- Cell 6 at j = 2777: u = 99 + 2777*128 = 355555, B = 204799762, arrivals 180/96. -/
theorem cell6_arrivals :
    iter 180 204799762 = 1 ∧ iter 96 1843197857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204799762 ↔ P 1843197857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 204799762 = iter 179 1843197857 := by
  decide +kernel
/-- Cell 7 at j = 2777: u = 35 + 2777*256 = 710947, B = 409505554, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 409505554 = 1 ∧ iter 105 3685549985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409505554 ↔ P 3685549985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 61495193. -/
theorem cell7_meet : iter 17 409505554 = iter 17 3685549985 := by
  decide +kernel
/-- Cell 8 at j = 2777: u = 419 + 2777*512 = 1422243, B = 819212050, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 819212050 = 1 ∧ iter 182 7372908449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819212050 ↔ P 7372908449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 12359. -/
theorem cell8_meet : iter 81 819212050 = iter 81 7372908449 := by
  decide +kernel
/-- Cell 9 at j = 2777: u = 675 + 2777*1024 = 2844323, B = 1638330130, arrivals 107/137. -/
theorem cell9_arrivals :
    iter 107 1638330130 = 1 ∧ iter 137 14744971169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1638330130 ↔ P 14744971169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1638330130 = iter 136 14744971169 := by
  decide +kernel
/-- Cell 10 at j = 2777: u = 163 + 2777*2048 = 5687459, B = 3275976466, arrivals 157/146. -/
theorem cell10_arrivals :
    iter 157 3275976466 = 1 ∧ iter 146 29483788193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3275976466 ↔ P 29483788193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3275976466 ≠ iter k 29483788193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2777: u = 1187 + 2777*4096 = 11375779, B = 6552448786, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 6552448786 = 1 ∧ iter 109 58972039073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6552448786 ↔ P 58972039073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 350253578. -/
theorem cell11_meet : iter 28 6552448786 = iter 28 58972039073 := by
  decide +kernel
/-- Cell 12 at j = 2777: u = 7331 + 2777*8192 = 22756515, B = 13107752722, arrivals 251/186. -/
theorem cell12_arrivals :
    iter 251 13107752722 = 1 ∧ iter 186 117969774497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13107752722 ↔ P 117969774497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13107752722 ≠ iter k 117969774497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2777: u = 3235 + 2777*16384 = 45501603, B = 26208923410, arrivals 114/149. -/
theorem cell13_arrivals :
    iter 114 26208923410 = 1 ∧ iter 149 235880310689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26208923410 ↔ P 235880310689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26208923410 ≠ iter k 235880310689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2777: u = 11427 + 2777*32768 = 91008163, B = 52420701970, arrivals 169/164. -/
theorem cell14_arrivals :
    iter 169 52420701970 = 1 ∧ iter 164 471786317729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52420701970 ↔ P 471786317729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52420701970 ≠ iter k 471786317729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2777: u = 27811 + 2777*131072 = 364014755, B = 209672498962, arrivals 166/133. -/
theorem cell16_arrivals :
    iter 166 209672498962 = 1 ∧ iter 133 1887052490657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209672498962 ↔ P 1887052490657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 209672498962 ≠ iter k 1887052490657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2777: u = 224419 + 2777*262144 = 728198307, B = 419442224914, arrivals 167/256. -/
theorem cell17_arrivals :
    iter 167 419442224914 = 1 ∧ iter 256 3774980024225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419442224914 ↔ P 3774980024225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 419442224914 ≠ iter k 3774980024225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2777: u = 93347 + 2777*524288 = 1456041123, B = 838679686930, arrivals 135/252. -/
theorem cell18_arrivals :
    iter 135 838679686930 = 1 ∧ iter 252 7548117182369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838679686930 ↔ P 7548117182369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 838679686930 ≠ iter k 7548117182369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2777: u = 409824419 + 2777*452984832 = 1258348702883, B = 724808852860690, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 724808852860690 = 1 ∧ iter 243 6523279675746209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724808852860690 ↔ P 6523279675746209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 151343044454. -/
theorem cell28_meet : iter 36 724808852860690 = iter 36 6523279675746209 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 2777: [0, 1, 2, 3, 4, 10, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3199186 ≠ iter k 28792673 ∧
    iter k 6398866 ≠ iter k 57589793 ∧
    iter k 12800530 ≠ iter k 115204769 ∧
    iter k 25599250 ≠ iter k 230393249 ∧
    iter k 51196690 ≠ iter k 460770209 ∧
    iter k 3275976466 ≠ iter k 29483788193 ∧
    iter k 13107752722 ≠ iter k 117969774497 ∧
    iter k 26208923410 ≠ iter k 235880310689 ∧
    iter k 52420701970 ≠ iter k 471786317729 ∧
    iter k 209672498962 ≠ iter k 1887052490657 ∧
    iter k 419442224914 ≠ iter k 3774980024225 ∧
    iter k 838679686930 ≠ iter k 7548117182369 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2777
