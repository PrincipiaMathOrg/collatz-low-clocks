set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1367.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1367, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1367 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1367.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1367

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










/-- Cell 0 at j = 1367: u = 0 + 1367*2 = 2734, B = 1574866, arrivals 100/146. -/
theorem cell0_arrivals :
    iter 100 1574866 = 1 ∧ iter 146 14173793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1574866 ↔ P 14173793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 1574866 = iter 145 14173793 := by
  decide +kernel
/-- Cell 1 at j = 1367: u = 1 + 1367*4 = 5469, B = 3150226, arrivals 44/85. -/
theorem cell1_arrivals :
    iter 44 3150226 = 1 ∧ iter 85 28352033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3150226 ↔ P 28352033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3150226 ≠ iter k 28352033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1367: u = 7 + 1367*8 = 10943, B = 6303250, arrivals 156/64. -/
theorem cell2_arrivals :
    iter 156 6303250 = 1 ∧ iter 64 56729249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6303250 ↔ P 56729249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 6303250 = iter 155 56729249 := by
  decide +kernel
/-- Cell 3 at j = 1367: u = 11 + 1367*16 = 21883, B = 12604690, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 12604690 = 1 ∧ iter 111 113442209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12604690 ↔ P 113442209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 40520. -/
theorem cell3_meet : iter 59 12604690 = iter 59 113442209 := by
  decide +kernel
/-- Cell 4 at j = 1367: u = 19 + 1367*32 = 43763, B = 25207570, arrivals 93/104. -/
theorem cell4_arrivals :
    iter 93 25207570 = 1 ∧ iter 104 226868129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25207570 ↔ P 226868129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25207570 ≠ iter k 226868129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1367: u = 3 + 1367*64 = 87491, B = 50394898, arrivals 178/121. -/
theorem cell5_arrivals :
    iter 178 50394898 = 1 ∧ iter 121 453554081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50394898 ↔ P 453554081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50394898 ≠ iter k 453554081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1367: u = 99 + 1367*128 = 175075, B = 100843282, arrivals 179/217. -/
theorem cell6_arrivals :
    iter 179 100843282 = 1 ∧ iter 217 907589537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100843282 ↔ P 907589537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 100843282 = iter 216 907589537 := by
  decide +kernel
/-- Cell 7 at j = 1367: u = 35 + 1367*256 = 349987, B = 201592594, arrivals 126/107. -/
theorem cell7_arrivals :
    iter 126 201592594 = 1 ∧ iter 107 1814333345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201592594 ↔ P 1814333345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 201592594 ≠ iter k 1814333345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1367: u = 419 + 1367*512 = 700323, B = 403386130, arrivals 97/173. -/
theorem cell8_arrivals :
    iter 97 403386130 = 1 ∧ iter 173 3630475169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403386130 ↔ P 3630475169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 403386130 = iter 172 3630475169 := by
  decide +kernel
/-- Cell 9 at j = 1367: u = 675 + 1367*1024 = 1400483, B = 806678290, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 806678290 = 1 ∧ iter 155 7260104609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806678290 ↔ P 7260104609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 6388157. -/
theorem cell9_meet : iter 26 806678290 = iter 26 7260104609 := by
  decide +kernel
/-- Cell 10 at j = 1367: u = 163 + 1367*2048 = 2799779, B = 1612672786, arrivals 156/221. -/
theorem cell10_arrivals :
    iter 156 1612672786 = 1 ∧ iter 221 14514055073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1612672786 ↔ P 14514055073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1612672786 ≠ iter k 14514055073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1367: u = 1187 + 1367*4096 = 5600419, B = 3225841426, arrivals 100/127. -/
theorem cell11_arrivals :
    iter 100 3225841426 = 1 ∧ iter 127 29032572833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3225841426 ↔ P 29032572833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3225841426 ≠ iter k 29032572833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1367: u = 7331 + 1367*8192 = 11205795, B = 6454538002, arrivals 177/166. -/
theorem cell12_arrivals :
    iter 177 6454538002 = 1 ∧ iter 166 58090842017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6454538002 ↔ P 58090842017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6454538002 ≠ iter k 58090842017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1367: u = 3235 + 1367*16384 = 22400163, B = 12902493970, arrivals 186/132. -/
theorem cell13_arrivals :
    iter 186 12902493970 = 1 ∧ iter 132 116122445729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12902493970 ↔ P 116122445729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 12902493970 = iter 185 116122445729 := by
  decide +kernel
/-- Cell 14 at j = 1367: u = 11427 + 1367*32768 = 44805283, B = 25807843090, arrivals 179/103. -/
theorem cell14_arrivals :
    iter 179 25807843090 = 1 ∧ iter 103 232270587809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25807843090 ↔ P 232270587809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 25807843090 = iter 178 232270587809 := by
  decide +kernel
/-- Cell 16 at j = 1367: u = 27811 + 1367*131072 = 179203235, B = 103221063442, arrivals 184/254. -/
theorem cell16_arrivals :
    iter 184 103221063442 = 1 ∧ iter 254 928989570977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103221063442 ↔ P 928989570977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 103221063442 = iter 253 928989570977 := by
  decide +kernel
/-- Cell 17 at j = 1367: u = 224419 + 1367*262144 = 358575267, B = 206539353874, arrivals 182/220. -/
theorem cell17_arrivals :
    iter 182 206539353874 = 1 ∧ iter 220 1858854184865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206539353874 ↔ P 1858854184865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 206539353874 = iter 219 1858854184865 := by
  decide +kernel
/-- Cell 18 at j = 1367: u = 93347 + 1367*524288 = 716795043, B = 412873944850, arrivals 210/164. -/
theorem cell18_arrivals :
    iter 210 412873944850 = 1 ∧ iter 164 3715865503649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412873944850 ↔ P 3715865503649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 412873944850 = iter 209 3715865503649 := by
  decide +kernel
/-- Cell 28 at j = 1367: u = 409824419 + 1367*452984832 = 619640089763, B = 356912691703570, arrivals 261/177. -/
theorem cell28_arrivals :
    iter 261 356912691703570 = 1 ∧ iter 177 3212214225332129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356912691703570 ↔ P 3212214225332129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 356912691703570 = iter 260 3212214225332129 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1367: [1, 4, 5, 7, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3150226 ≠ iter k 28352033 ∧
    iter k 25207570 ≠ iter k 226868129 ∧
    iter k 50394898 ≠ iter k 453554081 ∧
    iter k 201592594 ≠ iter k 1814333345 ∧
    iter k 1612672786 ≠ iter k 14514055073 ∧
    iter k 3225841426 ≠ iter k 29032572833 ∧
    iter k 6454538002 ≠ iter k 58090842017 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1367
