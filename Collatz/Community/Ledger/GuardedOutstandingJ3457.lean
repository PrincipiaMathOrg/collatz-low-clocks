set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3457.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3457, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3457 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3457.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3457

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










/-- Cell 0 at j = 3457: u = 0 + 3457*2 = 6914, B = 3982546, arrivals 141/233. -/
theorem cell0_arrivals :
    iter 141 3982546 = 1 ∧ iter 233 35842913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3982546 ↔ P 35842913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 232, value 2. -/
theorem cell0_meet : iter 232 3982546 = iter 232 35842913 := by
  decide +kernel
/-- Cell 1 at j = 3457: u = 1 + 3457*4 = 13829, B = 7965586, arrivals 188/85. -/
theorem cell1_arrivals :
    iter 188 7965586 = 1 ∧ iter 85 71690273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7965586 ↔ P 71690273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7965586 ≠ iter k 71690273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3457: u = 7 + 3457*8 = 27663, B = 15933970, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 15933970 = 1 ∧ iter 170 143405729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15933970 ↔ P 143405729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 3602. -/
theorem cell2_meet : iter 66 15933970 = iter 66 143405729 := by
  decide +kernel
/-- Cell 3 at j = 3457: u = 11 + 3457*16 = 55323, B = 31866130, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 31866130 = 1 ∧ iter 106 286795169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31866130 ↔ P 286795169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 6813470. -/
theorem cell3_meet : iter 26 31866130 = iter 26 286795169 := by
  decide +kernel
/-- Cell 4 at j = 3457: u = 19 + 3457*32 = 110643, B = 63730450, arrivals 153/107. -/
theorem cell4_arrivals :
    iter 153 63730450 = 1 ∧ iter 107 573574049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63730450 ↔ P 573574049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 63730450 = iter 152 573574049 := by
  decide +kernel
/-- Cell 5 at j = 3457: u = 3 + 3457*64 = 221251, B = 127440658, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 127440658 = 1 ∧ iter 108 1146965921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127440658 ↔ P 1146965921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 7663718. -/
theorem cell5_meet : iter 31 127440658 = iter 31 1146965921 := by
  decide +kernel
/-- Cell 6 at j = 3457: u = 99 + 3457*128 = 442595, B = 254934802, arrivals 90/155. -/
theorem cell6_arrivals :
    iter 90 254934802 = 1 ∧ iter 155 2294413217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254934802 ↔ P 2294413217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 254934802 ≠ iter k 2294413217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3457: u = 35 + 3457*256 = 885027, B = 509775634, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 509775634 = 1 ∧ iter 148 4587980705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509775634 ↔ P 4587980705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 76552688. -/
theorem cell7_meet : iter 17 509775634 = iter 17 4587980705 := by
  decide +kernel
/-- Cell 8 at j = 3457: u = 419 + 3457*512 = 1770403, B = 1019752210, arrivals 176/111. -/
theorem cell8_arrivals :
    iter 176 1019752210 = 1 ∧ iter 111 9177769889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019752210 ↔ P 9177769889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1019752210 ≠ iter k 9177769889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3457: u = 675 + 3457*1024 = 3540643, B = 2039410450, arrivals 123/272. -/
theorem cell9_arrivals :
    iter 123 2039410450 = 1 ∧ iter 272 18354694049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2039410450 ↔ P 18354694049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2039410450 ≠ iter k 18354694049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3457: u = 163 + 3457*2048 = 7080099, B = 4078137106, arrivals 121/173. -/
theorem cell10_arrivals :
    iter 121 4078137106 = 1 ∧ iter 173 36703233953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4078137106 ↔ P 36703233953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 4078137106 = iter 172 36703233953 := by
  decide +kernel
/-- Cell 11 at j = 3457: u = 1187 + 3457*4096 = 14161059, B = 8156770066, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 8156770066 = 1 ∧ iter 152 73410930593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8156770066 ↔ P 73410930593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 74, value 7202. -/
theorem cell11_meet : iter 74 8156770066 = iter 74 73410930593 := by
  decide +kernel
/-- Cell 12 at j = 3457: u = 7331 + 3457*8192 = 28327075, B = 16316395282, arrivals 115/161. -/
theorem cell12_arrivals :
    iter 115 16316395282 = 1 ∧ iter 161 146847557537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16316395282 ↔ P 146847557537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 16316395282 = iter 160 146847557537 := by
  decide +kernel
/-- Cell 13 at j = 3457: u = 3235 + 3457*16384 = 56642723, B = 32626208530, arrivals 176/127. -/
theorem cell13_arrivals :
    iter 176 32626208530 = 1 ∧ iter 127 293635876769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32626208530 ↔ P 293635876769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32626208530 ≠ iter k 293635876769 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3457: u = 11427 + 3457*32768 = 113290403, B = 65255272210, arrivals 117/177. -/
theorem cell14_arrivals :
    iter 117 65255272210 = 1 ∧ iter 177 587297449889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65255272210 ↔ P 587297449889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 65255272210 = iter 176 587297449889 := by
  decide +kernel
/-- Cell 16 at j = 3457: u = 27811 + 3457*131072 = 453143715, B = 261010779922, arrivals 157/179. -/
theorem cell16_arrivals :
    iter 157 261010779922 = 1 ∧ iter 179 2349097019297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261010779922 ↔ P 2349097019297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 261010779922 = iter 178 2349097019297 := by
  decide +kernel
/-- Cell 17 at j = 3457: u = 224419 + 3457*262144 = 906456227, B = 522118786834, arrivals 166/166. -/
theorem cell17_arrivals :
    iter 166 522118786834 = 1 ∧ iter 166 4699069081505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522118786834 ↔ P 4699069081505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 3278009. -/
theorem cell17_meet : iter 68 522118786834 = iter 68 4699069081505 := by
  decide +kernel
/-- Cell 18 at j = 3457: u = 93347 + 3457*524288 = 1812556963, B = 1044032810770, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 1044032810770 = 1 ∧ iter 181 9396295296929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044032810770 ↔ P 9396295296929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 40547. -/
theorem cell18_meet : iter 153 1044032810770 = iter 153 9396295296929 := by
  decide +kernel
/-- Cell 28 at j = 3457: u = 409824419 + 3457*452984832 = 1566378388643, B = 902233951858450, arrivals 191/218. -/
theorem cell28_arrivals :
    iter 191 902233951858450 = 1 ∧ iter 218 8120105566726049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902233951858450 ↔ P 8120105566726049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 902233951858450 ≠ iter k 8120105566726049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3457: [1, 6, 8, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7965586 ≠ iter k 71690273 ∧
    iter k 254934802 ≠ iter k 2294413217 ∧
    iter k 1019752210 ≠ iter k 9177769889 ∧
    iter k 2039410450 ≠ iter k 18354694049 ∧
    iter k 32626208530 ≠ iter k 293635876769 ∧
    iter k 902233951858450 ≠ iter k 8120105566726049 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3457
