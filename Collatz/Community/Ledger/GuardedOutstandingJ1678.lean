set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1678.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1678, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1678 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1678.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1678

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










/-- Cell 0 at j = 1678: u = 0 + 1678*2 = 3356, B = 1933138, arrivals 140/140. -/
theorem cell0_arrivals :
    iter 140 1933138 = 1 ∧ iter 140 17398241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1933138 ↔ P 17398241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 389. -/
theorem cell0_meet : iter 63 1933138 = iter 63 17398241 := by
  decide +kernel
/-- Cell 1 at j = 1678: u = 1 + 1678*4 = 6713, B = 3866770, arrivals 103/84. -/
theorem cell1_arrivals :
    iter 103 3866770 = 1 ∧ iter 84 34800929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3866770 ↔ P 34800929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3866770 ≠ iter k 34800929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1678: u = 7 + 1678*8 = 13431, B = 7736338, arrivals 85/123. -/
theorem cell2_arrivals :
    iter 85 7736338 = 1 ∧ iter 123 69627041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7736338 ↔ P 69627041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 7736338 = iter 122 69627041 := by
  decide +kernel
/-- Cell 3 at j = 1678: u = 11 + 1678*16 = 26859, B = 15470866, arrivals 78/124. -/
theorem cell3_arrivals :
    iter 78 15470866 = 1 ∧ iter 124 139237793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15470866 ↔ P 139237793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 15470866 = iter 123 139237793 := by
  decide +kernel
/-- Cell 4 at j = 1678: u = 19 + 1678*32 = 53715, B = 30939922, arrivals 144/152. -/
theorem cell4_arrivals :
    iter 144 30939922 = 1 ∧ iter 152 278459297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30939922 ↔ P 278459297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 30939922 = iter 151 278459297 := by
  decide +kernel
/-- Cell 5 at j = 1678: u = 3 + 1678*64 = 107395, B = 61859602, arrivals 88/145. -/
theorem cell5_arrivals :
    iter 88 61859602 = 1 ∧ iter 145 556736417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61859602 ↔ P 556736417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61859602 ≠ iter k 556736417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1678: u = 99 + 1678*128 = 214883, B = 123772690, arrivals 81/127. -/
theorem cell6_arrivals :
    iter 81 123772690 = 1 ∧ iter 127 1113954209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123772690 ↔ P 1113954209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 123772690 = iter 126 1113954209 := by
  decide +kernel
/-- Cell 7 at j = 1678: u = 35 + 1678*256 = 429603, B = 247451410, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 247451410 = 1 ∧ iter 131 2227062689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247451410 ↔ P 2227062689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 5225573. -/
theorem cell7_meet : iter 23 247451410 = iter 23 2227062689 := by
  decide +kernel
/-- Cell 8 at j = 1678: u = 419 + 1678*512 = 859555, B = 495103762, arrivals 83/83. -/
theorem cell8_arrivals :
    iter 83 495103762 = 1 ∧ iter 83 4455933857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495103762 ↔ P 4455933857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 55762067. -/
theorem cell8_meet : iter 19 495103762 = iter 19 4455933857 := by
  decide +kernel
/-- Cell 9 at j = 1678: u = 675 + 1678*1024 = 1718947, B = 990113554, arrivals 111/84. -/
theorem cell9_arrivals :
    iter 111 990113554 = 1 ∧ iter 84 8911021985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990113554 ↔ P 8911021985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 990113554 ≠ iter k 8911021985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1678: u = 163 + 1678*2048 = 3436707, B = 1979543314, arrivals 150/150. -/
theorem cell10_arrivals :
    iter 150 1979543314 = 1 ∧ iter 150 17815889825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1979543314 ↔ P 17815889825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 73, value 389. -/
theorem cell10_meet : iter 73 1979543314 = iter 73 17815889825 := by
  decide +kernel
/-- Cell 11 at j = 1678: u = 1187 + 1678*4096 = 6874275, B = 3959582482, arrivals 135/170. -/
theorem cell11_arrivals :
    iter 135 3959582482 = 1 ∧ iter 170 35636242337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3959582482 ↔ P 35636242337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3959582482 ≠ iter k 35636242337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1678: u = 7331 + 1678*8192 = 13753507, B = 7922020114, arrivals 95/114. -/
theorem cell12_arrivals :
    iter 95 7922020114 = 1 ∧ iter 114 71298181025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7922020114 ↔ P 71298181025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7922020114 ≠ iter k 71298181025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1678: u = 3235 + 1678*16384 = 27495587, B = 15837458194, arrivals 153/172. -/
theorem cell13_arrivals :
    iter 153 15837458194 = 1 ∧ iter 172 142537123745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15837458194 ↔ P 142537123745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15837458194 ≠ iter k 142537123745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1678: u = 11427 + 1678*32768 = 54996131, B = 31677771538, arrivals 116/146. -/
theorem cell14_arrivals :
    iter 116 31677771538 = 1 ∧ iter 146 285099943841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31677771538 ↔ P 285099943841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 145, value 2. -/
theorem cell14_meet : iter 145 31677771538 = iter 145 285099943841 := by
  decide +kernel
/-- Cell 16 at j = 1678: u = 27811 + 1678*131072 = 219966627, B = 126700777234, arrivals 175/148. -/
theorem cell16_arrivals :
    iter 175 126700777234 = 1 ∧ iter 148 1140306995105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126700777234 ↔ P 1140306995105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126700777234 ≠ iter k 1140306995105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1678: u = 224419 + 1678*262144 = 440102051, B = 253498781458, arrivals 157/176. -/
theorem cell17_arrivals :
    iter 157 253498781458 = 1 ∧ iter 176 2281489033121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253498781458 ↔ P 2281489033121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 253498781458 ≠ iter k 2281489033121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1678: u = 93347 + 1678*524288 = 879848611, B = 506792800018, arrivals 158/215. -/
theorem cell18_arrivals :
    iter 158 506792800018 = 1 ∧ iter 215 4561135200161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506792800018 ↔ P 4561135200161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 506792800018 ≠ iter k 4561135200161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1678: u = 409824419 + 1678*452984832 = 760518372515, B = 438058582568722, arrivals 193/307. -/
theorem cell28_arrivals :
    iter 193 438058582568722 = 1 ∧ iter 307 3942527243118497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438058582568722 ↔ P 3942527243118497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 306, value 2. -/
theorem cell28_meet : iter 306 438058582568722 = iter 306 3942527243118497 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1678: [1, 5, 9, 11, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3866770 ≠ iter k 34800929 ∧
    iter k 61859602 ≠ iter k 556736417 ∧
    iter k 990113554 ≠ iter k 8911021985 ∧
    iter k 3959582482 ≠ iter k 35636242337 ∧
    iter k 7922020114 ≠ iter k 71298181025 ∧
    iter k 15837458194 ≠ iter k 142537123745 ∧
    iter k 126700777234 ≠ iter k 1140306995105 ∧
    iter k 253498781458 ≠ iter k 2281489033121 ∧
    iter k 506792800018 ≠ iter k 4561135200161 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1678
