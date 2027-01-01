set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3554.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3554, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3554 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3554.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3554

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










/-- Cell 0 at j = 3554: u = 0 + 3554*2 = 7108, B = 4094290, arrivals 76/195. -/
theorem cell0_arrivals :
    iter 76 4094290 = 1 ∧ iter 195 36848609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4094290 ↔ P 36848609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4094290 ≠ iter k 36848609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3554: u = 1 + 3554*4 = 14217, B = 8189074, arrivals 131/77. -/
theorem cell1_arrivals :
    iter 131 8189074 = 1 ∧ iter 77 73701665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8189074 ↔ P 73701665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8189074 = iter 130 73701665 := by
  decide +kernel
/-- Cell 2 at j = 3554: u = 7 + 3554*8 = 28439, B = 16380946, arrivals 78/75. -/
theorem cell2_arrivals :
    iter 78 16380946 = 1 ∧ iter 75 147428513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16380946 ↔ P 147428513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16380946 ≠ iter k 147428513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3554: u = 11 + 3554*16 = 56875, B = 32760082, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 32760082 = 1 ∧ iter 152 294840737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32760082 ↔ P 294840737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 1172. -/
theorem cell3_meet : iter 75 32760082 = iter 75 294840737 := by
  decide +kernel
/-- Cell 4 at j = 3554: u = 19 + 3554*32 = 113747, B = 65518354, arrivals 134/153. -/
theorem cell4_arrivals :
    iter 134 65518354 = 1 ∧ iter 153 589665185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65518354 ↔ P 589665185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65518354 ≠ iter k 589665185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3554: u = 3 + 3554*64 = 227459, B = 131016466, arrivals 116/154. -/
theorem cell5_arrivals :
    iter 116 131016466 = 1 ∧ iter 154 1179148193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131016466 ↔ P 1179148193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 131016466 = iter 153 1179148193 := by
  decide +kernel
/-- Cell 6 at j = 3554: u = 99 + 3554*128 = 455011, B = 262086418, arrivals 131/155. -/
theorem cell6_arrivals :
    iter 131 262086418 = 1 ∧ iter 155 2358777761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262086418 ↔ P 2358777761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 262086418 = iter 154 2358777761 := by
  decide +kernel
/-- Cell 7 at j = 3554: u = 35 + 3554*256 = 909859, B = 524078866, arrivals 194/156. -/
theorem cell7_arrivals :
    iter 194 524078866 = 1 ∧ iter 156 4716709793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524078866 ↔ P 4716709793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 524078866 = iter 193 4716709793 := by
  decide +kernel
/-- Cell 8 at j = 3554: u = 419 + 3554*512 = 1820067, B = 1048358674, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1048358674 = 1 ∧ iter 157 9435228065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048358674 ↔ P 9435228065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 91, value 47. -/
theorem cell8_meet : iter 91 1048358674 = iter 91 9435228065 := by
  decide +kernel
/-- Cell 9 at j = 3554: u = 675 + 3554*1024 = 3639971, B = 2096623378, arrivals 334/158. -/
theorem cell9_arrivals :
    iter 334 2096623378 = 1 ∧ iter 158 18869610401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2096623378 ↔ P 18869610401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 333, value 2. -/
theorem cell9_meet : iter 333 2096623378 = iter 333 18869610401 := by
  decide +kernel
/-- Cell 10 at j = 3554: u = 163 + 3554*2048 = 7278755, B = 4192562962, arrivals 197/121. -/
theorem cell10_arrivals :
    iter 197 4192562962 = 1 ∧ iter 121 37733066657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4192562962 ↔ P 37733066657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4192562962 = iter 196 37733066657 := by
  decide +kernel
/-- Cell 11 at j = 3554: u = 1187 + 3554*4096 = 14558371, B = 8385621778, arrivals 122/141. -/
theorem cell11_arrivals :
    iter 122 8385621778 = 1 ∧ iter 141 75470596001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8385621778 ↔ P 75470596001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8385621778 ≠ iter k 75470596001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3554: u = 7331 + 3554*8192 = 29121699, B = 16774098706, arrivals 161/161. -/
theorem cell12_arrivals :
    iter 161 16774098706 = 1 ∧ iter 161 150966888353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16774098706 ↔ P 150966888353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 45, value 1662320. -/
theorem cell12_meet : iter 45 16774098706 = iter 45 150966888353 := by
  decide +kernel
/-- Cell 13 at j = 3554: u = 3235 + 3554*16384 = 58231971, B = 33541615378, arrivals 200/208. -/
theorem cell13_arrivals :
    iter 200 33541615378 = 1 ∧ iter 208 301874538401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33541615378 ↔ P 301874538401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 33541615378 = iter 207 301874538401 := by
  decide +kernel
/-- Cell 14 at j = 3554: u = 11427 + 3554*32768 = 116468899, B = 67086085906, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 67086085906 = 1 ∧ iter 209 603774773153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67086085906 ↔ P 603774773153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 533063. -/
theorem cell14_meet : iter 74 67086085906 = iter 74 603774773153 := by
  decide +kernel
/-- Cell 16 at j = 3554: u = 27811 + 3554*131072 = 465857699, B = 268334034706, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 268334034706 = 1 ∧ iter 127 2415006312353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268334034706 ↔ P 2415006312353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 597645236. -/
theorem cell16_meet : iter 31 268334034706 = iter 31 2415006312353 := by
  decide +kernel
/-- Cell 17 at j = 3554: u = 224419 + 3554*262144 = 931884195, B = 536765296402, arrivals 174/142. -/
theorem cell17_arrivals :
    iter 174 536765296402 = 1 ∧ iter 142 4830887667617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536765296402 ↔ P 4830887667617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 536765296402 = iter 173 4830887667617 := by
  decide +kernel
/-- Cell 18 at j = 3554: u = 93347 + 3554*524288 = 1863412899, B = 1073325829906, arrivals 213/224. -/
theorem cell18_arrivals :
    iter 213 1073325829906 = 1 ∧ iter 224 9659932469153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073325829906 ↔ P 9659932469153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1073325829906 ≠ iter k 9659932469153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3554: u = 409824419 + 3554*452984832 = 1610317917347, B = 927543120391954, arrivals 199/386. -/
theorem cell28_arrivals :
    iter 199 927543120391954 = 1 ∧ iter 386 8347888083527585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927543120391954 ↔ P 8347888083527585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 927543120391954 ≠ iter k 8347888083527585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3554: [0, 2, 4, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4094290 ≠ iter k 36848609 ∧
    iter k 16380946 ≠ iter k 147428513 ∧
    iter k 65518354 ≠ iter k 589665185 ∧
    iter k 8385621778 ≠ iter k 75470596001 ∧
    iter k 1073325829906 ≠ iter k 9659932469153 ∧
    iter k 927543120391954 ≠ iter k 8347888083527585 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3554
