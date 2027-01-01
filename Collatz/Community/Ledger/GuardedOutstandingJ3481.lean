set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3481.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3481, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3481 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3481.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3481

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










/-- Cell 0 at j = 3481: u = 0 + 3481*2 = 6962, B = 4010194, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 4010194 = 1 ∧ iter 79 36091745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4010194 ↔ P 36091745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 38153. -/
theorem cell0_meet : iter 40 4010194 = iter 40 36091745 := by
  decide +kernel
/-- Cell 1 at j = 3481: u = 1 + 3481*4 = 13925, B = 8020882, arrivals 66/112. -/
theorem cell1_arrivals :
    iter 66 8020882 = 1 ∧ iter 112 72187937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8020882 ↔ P 72187937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 8020882 = iter 111 72187937 := by
  decide +kernel
/-- Cell 2 at j = 3481: u = 7 + 3481*8 = 27855, B = 16044562, arrivals 151/97. -/
theorem cell2_arrivals :
    iter 151 16044562 = 1 ∧ iter 97 144401057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16044562 ↔ P 144401057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 16044562 = iter 150 144401057 := by
  decide +kernel
/-- Cell 3 at j = 3481: u = 11 + 3481*16 = 55707, B = 32087314, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 32087314 = 1 ∧ iter 152 288785825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32087314 ↔ P 288785825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 81497. -/
theorem cell3_meet : iter 53 32087314 = iter 53 288785825 := by
  decide +kernel
/-- Cell 4 at j = 3481: u = 19 + 3481*32 = 111411, B = 64172818, arrivals 83/183. -/
theorem cell4_arrivals :
    iter 83 64172818 = 1 ∧ iter 183 577555361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64172818 ↔ P 577555361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 64172818 = iter 182 577555361 := by
  decide +kernel
/-- Cell 5 at j = 3481: u = 3 + 3481*64 = 222787, B = 128325394, arrivals 146/84. -/
theorem cell5_arrivals :
    iter 146 128325394 = 1 ∧ iter 84 1154928545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128325394 ↔ P 1154928545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 128325394 = iter 145 1154928545 := by
  decide +kernel
/-- Cell 6 at j = 3481: u = 99 + 3481*128 = 445667, B = 256704274, arrivals 85/101. -/
theorem cell6_arrivals :
    iter 85 256704274 = 1 ∧ iter 101 2310338465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256704274 ↔ P 2310338465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 2. -/
theorem cell6_meet : iter 100 256704274 = iter 100 2310338465 := by
  decide +kernel
/-- Cell 7 at j = 3481: u = 35 + 3481*256 = 891171, B = 513314578, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 513314578 = 1 ∧ iter 156 4619831201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513314578 ↔ P 4619831201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 77084129. -/
theorem cell7_meet : iter 17 513314578 = iter 17 4619831201 := by
  decide +kernel
/-- Cell 8 at j = 3481: u = 419 + 3481*512 = 1782691, B = 1026830098, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1026830098 = 1 ∧ iter 157 9241470881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026830098 ↔ P 9241470881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 38. -/
theorem cell8_meet : iter 142 1026830098 = iter 142 9241470881 := by
  decide +kernel
/-- Cell 9 at j = 3481: u = 675 + 3481*1024 = 3565219, B = 2053566226, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 2053566226 = 1 ∧ iter 142 18482096033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2053566226 ↔ P 18482096033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 4573793. -/
theorem cell9_meet : iter 31 2053566226 = iter 31 18482096033 := by
  decide +kernel
/-- Cell 10 at j = 3481: u = 163 + 3481*2048 = 7129251, B = 4106448658, arrivals 197/216. -/
theorem cell10_arrivals :
    iter 197 4106448658 = 1 ∧ iter 216 36958037921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4106448658 ↔ P 36958037921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4106448658 ≠ iter k 36958037921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3481: u = 1187 + 3481*4096 = 14259363, B = 8213393170, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8213393170 = 1 ∧ iter 187 73920538529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8213393170 ↔ P 73920538529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 195127751. -/
theorem cell11_meet : iter 26 8213393170 = iter 26 73920538529 := by
  decide +kernel
/-- Cell 12 at j = 3481: u = 7331 + 3481*8192 = 28523683, B = 16429641490, arrivals 107/161. -/
theorem cell12_arrivals :
    iter 107 16429641490 = 1 ∧ iter 161 147866773409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16429641490 ↔ P 147866773409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 16429641490 = iter 160 147866773409 := by
  decide +kernel
/-- Cell 13 at j = 3481: u = 3235 + 3481*16384 = 57035939, B = 32852700946, arrivals 192/219. -/
theorem cell13_arrivals :
    iter 192 32852700946 = 1 ∧ iter 219 295674308513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32852700946 ↔ P 295674308513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32852700946 ≠ iter k 295674308513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3481: u = 11427 + 3481*32768 = 114076835, B = 65708257042, arrivals 258/258. -/
theorem cell14_arrivals :
    iter 258 65708257042 = 1 ∧ iter 258 591374313377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65708257042 ↔ P 591374313377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 847739. -/
theorem cell14_meet : iter 105 65708257042 = iter 105 591374313377 := by
  decide +kernel
/-- Cell 16 at j = 3481: u = 27811 + 3481*131072 = 456289443, B = 262822719250, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 262822719250 = 1 ∧ iter 127 2365404473249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262822719250 ↔ P 2365404473249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 146342549. -/
theorem cell16_meet : iter 33 262822719250 = iter 33 2365404473249 := by
  decide +kernel
/-- Cell 17 at j = 3481: u = 224419 + 3481*262144 = 912747683, B = 525742665490, arrivals 96/166. -/
theorem cell17_arrivals :
    iter 96 525742665490 = 1 ∧ iter 166 4731683989409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525742665490 ↔ P 4731683989409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 525742665490 = iter 165 4731683989409 := by
  decide +kernel
/-- Cell 18 at j = 3481: u = 93347 + 3481*524288 = 1825139875, B = 1051280568082, arrivals 129/224. -/
theorem cell18_arrivals :
    iter 129 1051280568082 = 1 ∧ iter 224 9461525112737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051280568082 ↔ P 9461525112737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1051280568082 ≠ iter k 9461525112737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3481: u = 409824419 + 3481*452984832 = 1577250024611, B = 908496014176018, arrivals 102/102. -/
theorem cell28_arrivals :
    iter 102 908496014176018 = 1 ∧ iter 102 8176464127584161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908496014176018 ↔ P 8176464127584161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 189697672865. -/
theorem cell28_meet : iter 36 908496014176018 = iter 36 8176464127584161 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3481: [10, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4106448658 ≠ iter k 36958037921 ∧
    iter k 32852700946 ≠ iter k 295674308513 ∧
    iter k 1051280568082 ≠ iter k 9461525112737 :=
  ⟨cell10_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3481
