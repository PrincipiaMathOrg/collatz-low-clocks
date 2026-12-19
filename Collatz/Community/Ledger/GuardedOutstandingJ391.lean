set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 391.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 391, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 391 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 391.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ391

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










/-- Cell 0 at j = 391: u = 0 + 391*2 = 782, B = 450514, arrivals 76/149. -/
theorem cell0_arrivals :
    iter 76 450514 = 1 ∧ iter 149 4054625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450514 ↔ P 4054625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 450514 ≠ iter k 4054625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 391: u = 1 + 391*4 = 1565, B = 901522, arrivals 47/150. -/
theorem cell1_arrivals :
    iter 47 901522 = 1 ∧ iter 150 8113697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901522 ↔ P 8113697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 901522 ≠ iter k 8113697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 391: u = 7 + 391*8 = 3135, B = 1805842, arrivals 62/178. -/
theorem cell2_arrivals :
    iter 62 1805842 = 1 ∧ iter 178 16252577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1805842 ↔ P 16252577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 1805842 = iter 177 16252577 := by
  decide +kernel
/-- Cell 3 at j = 391: u = 11 + 391*16 = 6267, B = 3609874, arrivals 152/198. -/
theorem cell3_arrivals :
    iter 152 3609874 = 1 ∧ iter 198 32488865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3609874 ↔ P 32488865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 3609874 = iter 197 32488865 := by
  decide +kernel
/-- Cell 4 at j = 391: u = 19 + 391*32 = 12531, B = 7217938, arrivals 153/99. -/
theorem cell4_arrivals :
    iter 153 7217938 = 1 ∧ iter 99 64961441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7217938 ↔ P 64961441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 7217938 = iter 152 64961441 := by
  decide +kernel
/-- Cell 5 at j = 391: u = 3 + 391*64 = 25027, B = 14415634, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 14415634 = 1 ∧ iter 154 129740705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14415634 ↔ P 129740705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 3260. -/
theorem cell5_meet : iter 66 14415634 = iter 66 129740705 := by
  decide +kernel
/-- Cell 6 at j = 391: u = 99 + 391*128 = 50147, B = 28884754, arrivals 174/66. -/
theorem cell6_arrivals :
    iter 174 28884754 = 1 ∧ iter 66 259962785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28884754 ↔ P 259962785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 28884754 = iter 173 259962785 := by
  decide +kernel
/-- Cell 7 at j = 391: u = 35 + 391*256 = 100131, B = 57675538, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 57675538 = 1 ∧ iter 156 519079841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57675538 ↔ P 519079841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 4624472. -/
theorem cell7_meet : iter 29 57675538 = iter 29 519079841 := by
  decide +kernel
/-- Cell 8 at j = 391: u = 419 + 391*512 = 200611, B = 115552018, arrivals 157/176. -/
theorem cell8_arrivals :
    iter 157 115552018 = 1 ∧ iter 176 1039968161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115552018 ↔ P 1039968161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 115552018 ≠ iter k 1039968161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 391: u = 675 + 391*1024 = 401059, B = 231010066, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 231010066 = 1 ∧ iter 158 2079090593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231010066 ↔ P 2079090593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 86933. -/
theorem cell9_meet : iter 51 231010066 = iter 51 2079090593 := by
  decide +kernel
/-- Cell 10 at j = 391: u = 163 + 391*2048 = 800931, B = 461336338, arrivals 70/159. -/
theorem cell10_arrivals :
    iter 70 461336338 = 1 ∧ iter 159 4152027041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461336338 ↔ P 4152027041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 461336338 ≠ iter k 4152027041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 391: u = 1187 + 391*4096 = 1602723, B = 923168530, arrivals 187/244. -/
theorem cell11_arrivals :
    iter 187 923168530 = 1 ∧ iter 244 8308516769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923168530 ↔ P 8308516769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 923168530 ≠ iter k 8308516769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 391: u = 7331 + 391*8192 = 3210403, B = 1849192210, arrivals 169/142. -/
theorem cell12_arrivals :
    iter 169 1849192210 = 1 ∧ iter 142 16642729889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1849192210 ↔ P 16642729889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1849192210 ≠ iter k 16642729889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 391: u = 3235 + 391*16384 = 6409379, B = 3691802386, arrivals 108/143. -/
theorem cell13_arrivals :
    iter 108 3691802386 = 1 ∧ iter 143 33226221473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3691802386 ↔ P 33226221473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3691802386 ≠ iter k 33226221473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 391: u = 11427 + 391*32768 = 12823715, B = 7386459922, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 7386459922 = 1 ∧ iter 190 66478139297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7386459922 ↔ P 66478139297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 1343. -/
theorem cell14_meet : iter 127 7386459922 = iter 127 66478139297 := by
  decide +kernel
/-- Cell 16 at j = 391: u = 27811 + 391*131072 = 51276963, B = 29535530770, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 29535530770 = 1 ∧ iter 203 265819776929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29535530770 ↔ P 265819776929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 65782820. -/
theorem cell16_meet : iter 31 29535530770 = iter 31 265819776929 := by
  decide +kernel
/-- Cell 17 at j = 391: u = 224419 + 391*262144 = 102722723, B = 59168288530, arrivals 204/131. -/
theorem cell17_arrivals :
    iter 204 59168288530 = 1 ∧ iter 131 532514596769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59168288530 ↔ P 532514596769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 59168288530 ≠ iter k 532514596769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 391: u = 93347 + 391*524288 = 205089955, B = 118131814162, arrivals 129/129. -/
theorem cell18_arrivals :
    iter 129 118131814162 = 1 ∧ iter 129 1063186327457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118131814162 ↔ P 1063186327457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 74. -/
theorem cell18_meet : iter 113 118131814162 = iter 113 1063186327457 := by
  decide +kernel
/-- Cell 28 at j = 391: u = 409824419 + 391*452984832 = 177526893731, B = 102255490789138, arrivals 180/183. -/
theorem cell28_arrivals :
    iter 180 102255490789138 = 1 ∧ iter 183 920299417102241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102255490789138 ↔ P 920299417102241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 102255490789138 ≠ iter k 920299417102241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 391: [0, 1, 8, 10, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 450514 ≠ iter k 4054625 ∧
    iter k 901522 ≠ iter k 8113697 ∧
    iter k 115552018 ≠ iter k 1039968161 ∧
    iter k 461336338 ≠ iter k 4152027041 ∧
    iter k 923168530 ≠ iter k 8308516769 ∧
    iter k 1849192210 ≠ iter k 16642729889 ∧
    iter k 3691802386 ≠ iter k 33226221473 ∧
    iter k 59168288530 ≠ iter k 532514596769 ∧
    iter k 102255490789138 ≠ iter k 920299417102241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ391
