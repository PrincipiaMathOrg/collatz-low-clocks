set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3251.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3251, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3251 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3251.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3251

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










/-- Cell 0 at j = 3251: u = 0 + 3251*2 = 6502, B = 3745234, arrivals 106/122. -/
theorem cell0_arrivals :
    iter 106 3745234 = 1 ∧ iter 122 33707105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3745234 ↔ P 33707105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3745234 = iter 121 33707105 := by
  decide +kernel
/-- Cell 1 at j = 3251: u = 1 + 3251*4 = 13005, B = 7490962, arrivals 134/107. -/
theorem cell1_arrivals :
    iter 134 7490962 = 1 ∧ iter 107 67418657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7490962 ↔ P 67418657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7490962 ≠ iter k 67418657 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3251: u = 7 + 3251*8 = 26015, B = 14984722, arrivals 108/181. -/
theorem cell2_arrivals :
    iter 108 14984722 = 1 ∧ iter 181 134862497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14984722 ↔ P 134862497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14984722 ≠ iter k 134862497 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3251: u = 11 + 3251*16 = 52027, B = 29967634, arrivals 193/182. -/
theorem cell3_arrivals :
    iter 193 29967634 = 1 ∧ iter 182 269708705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29967634 ↔ P 269708705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29967634 ≠ iter k 269708705 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3251: u = 19 + 3251*32 = 104051, B = 59933458, arrivals 110/194. -/
theorem cell4_arrivals :
    iter 110 59933458 = 1 ∧ iter 194 539401121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59933458 ↔ P 539401121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 59933458 = iter 193 539401121 := by
  decide +kernel
/-- Cell 5 at j = 3251: u = 3 + 3251*64 = 208067, B = 119846674, arrivals 165/184. -/
theorem cell5_arrivals :
    iter 165 119846674 = 1 ∧ iter 184 1078620065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119846674 ↔ P 1078620065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119846674 ≠ iter k 1078620065 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3251: u = 99 + 3251*128 = 416227, B = 239746834, arrivals 96/185. -/
theorem cell6_arrivals :
    iter 96 239746834 = 1 ∧ iter 185 2157721505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239746834 ↔ P 2157721505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 239746834 ≠ iter k 2157721505 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3251: u = 35 + 3251*256 = 832291, B = 479399698, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 479399698 = 1 ∧ iter 186 4314597281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479399698 ↔ P 4314597281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 161980094. -/
theorem cell7_meet : iter 19 479399698 = iter 19 4314597281 := by
  decide +kernel
/-- Cell 8 at j = 3251: u = 419 + 3251*512 = 1664931, B = 959000338, arrivals 122/187. -/
theorem cell8_arrivals :
    iter 122 959000338 = 1 ∧ iter 187 8631003041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959000338 ↔ P 8631003041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 959000338 ≠ iter k 8631003041 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3251: u = 675 + 3251*1024 = 3329699, B = 1917906706, arrivals 99/115. -/
theorem cell9_arrivals :
    iter 99 1917906706 = 1 ∧ iter 115 17261160353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1917906706 ↔ P 17261160353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 114, value 2. -/
theorem cell9_meet : iter 114 1917906706 = iter 114 17261160353 := by
  decide +kernel
/-- Cell 10 at j = 3251: u = 163 + 3251*2048 = 6658211, B = 3835129618, arrivals 135/189. -/
theorem cell10_arrivals :
    iter 135 3835129618 = 1 ∧ iter 189 34516166561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3835129618 ↔ P 34516166561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3835129618 = iter 188 34516166561 := by
  decide +kernel
/-- Cell 11 at j = 3251: u = 1187 + 3251*4096 = 13317283, B = 7670755090, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7670755090 = 1 ∧ iter 190 69036795809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7670755090 ↔ P 69036795809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 94, value 10298. -/
theorem cell11_meet : iter 94 7670755090 = iter 94 69036795809 := by
  decide +kernel
/-- Cell 12 at j = 3251: u = 7331 + 3251*8192 = 26639523, B = 15344365330, arrivals 118/137. -/
theorem cell12_arrivals :
    iter 118 15344365330 = 1 ∧ iter 137 138099287969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15344365330 ↔ P 138099287969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15344365330 ≠ iter k 138099287969 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3251: u = 3235 + 3251*16384 = 53267619, B = 30682148626, arrivals 192/203. -/
theorem cell13_arrivals :
    iter 192 30682148626 = 1 ∧ iter 203 276139337633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30682148626 ↔ P 276139337633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30682148626 ≠ iter k 276139337633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3251: u = 11427 + 3251*32768 = 106540195, B = 61367152402, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 61367152402 = 1 ∧ iter 193 552304371617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61367152402 ↔ P 552304371617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 20. -/
theorem cell14_meet : iter 187 61367152402 = iter 187 552304371617 := by
  decide +kernel
/-- Cell 16 at j = 3251: u = 27811 + 3251*131072 = 426142883, B = 245458300690, arrivals 190/195. -/
theorem cell16_arrivals :
    iter 190 245458300690 = 1 ∧ iter 195 2209124706209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245458300690 ↔ P 2209124706209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 245458300690 ≠ iter k 2209124706209 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3251: u = 224419 + 3251*262144 = 852454563, B = 491013828370, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 491013828370 = 1 ∧ iter 139 4419124455329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491013828370 ↔ P 4419124455329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 164226332. -/
theorem cell17_meet : iter 48 491013828370 = iter 48 4419124455329 := by
  decide +kernel
/-- Cell 18 at j = 3251: u = 93347 + 3251*524288 = 1704553635, B = 981822893842, arrivals 197/224. -/
theorem cell18_arrivals :
    iter 197 981822893842 = 1 ∧ iter 224 8836406044577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981822893842 ↔ P 8836406044577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 981822893842 ≠ iter k 8836406044577 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3251: u = 409824419 + 3251*452984832 = 1473063513251, B = 848484583632658, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 848484583632658 = 1 ∧ iter 267 7636361252693921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848484583632658 ↔ P 7636361252693921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 189191562302. -/
theorem cell28_meet : iter 47 848484583632658 = iter 47 7636361252693921 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3251: [1, 2, 3, 5, 6, 8, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7490962 ≠ iter k 67418657 ∧
    iter k 14984722 ≠ iter k 134862497 ∧
    iter k 29967634 ≠ iter k 269708705 ∧
    iter k 119846674 ≠ iter k 1078620065 ∧
    iter k 239746834 ≠ iter k 2157721505 ∧
    iter k 959000338 ≠ iter k 8631003041 ∧
    iter k 15344365330 ≠ iter k 138099287969 ∧
    iter k 30682148626 ≠ iter k 276139337633 ∧
    iter k 245458300690 ≠ iter k 2209124706209 ∧
    iter k 981822893842 ≠ iter k 8836406044577 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3251
