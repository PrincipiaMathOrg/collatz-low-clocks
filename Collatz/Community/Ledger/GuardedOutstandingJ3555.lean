set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3555.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3555, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3555 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3555.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3555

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










/-- Cell 0 at j = 3555: u = 0 + 3555*2 = 7110, B = 4095442, arrivals 73/76. -/
theorem cell0_arrivals :
    iter 73 4095442 = 1 ∧ iter 76 36858977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4095442 ↔ P 36858977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4095442 ≠ iter k 36858977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3555: u = 1 + 3555*4 = 14221, B = 8191378, arrivals 169/74. -/
theorem cell1_arrivals :
    iter 169 8191378 = 1 ∧ iter 74 73722401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8191378 ↔ P 73722401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8191378 ≠ iter k 73722401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3555: u = 7 + 3555*8 = 28447, B = 16385554, arrivals 189/151. -/
theorem cell2_arrivals :
    iter 189 16385554 = 1 ∧ iter 151 147469985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16385554 ↔ P 147469985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 16385554 = iter 188 147469985 := by
  decide +kernel
/-- Cell 3 at j = 3555: u = 11 + 3555*16 = 56891, B = 32769298, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 32769298 = 1 ∧ iter 152 294923681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32769298 ↔ P 294923681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 20. -/
theorem cell3_meet : iter 146 32769298 = iter 146 294923681 := by
  decide +kernel
/-- Cell 4 at j = 3555: u = 19 + 3555*32 = 113779, B = 65536786, arrivals 153/172. -/
theorem cell4_arrivals :
    iter 153 65536786 = 1 ∧ iter 172 589831073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65536786 ↔ P 589831073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65536786 ≠ iter k 589831073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3555: u = 3 + 3555*64 = 227523, B = 131053330, arrivals 135/130. -/
theorem cell5_arrivals :
    iter 135 131053330 = 1 ∧ iter 130 1179479969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131053330 ↔ P 1179479969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131053330 ≠ iter k 1179479969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3555: u = 99 + 3555*128 = 455139, B = 262160146, arrivals 82/174. -/
theorem cell6_arrivals :
    iter 82 262160146 = 1 ∧ iter 174 2359441313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262160146 ↔ P 2359441313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 262160146 = iter 173 2359441313 := by
  decide +kernel
/-- Cell 7 at j = 3555: u = 35 + 3555*256 = 910115, B = 524226322, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 524226322 = 1 ∧ iter 156 4718036897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524226322 ↔ P 4718036897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 76, value 3125. -/
theorem cell7_meet : iter 76 524226322 = iter 76 4718036897 := by
  decide +kernel
/-- Cell 8 at j = 3555: u = 419 + 3555*512 = 1820579, B = 1048653586, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1048653586 = 1 ∧ iter 176 9437882273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048653586 ↔ P 9437882273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 1662752. -/
theorem cell8_meet : iter 41 1048653586 = iter 41 9437882273 := by
  decide +kernel
/-- Cell 9 at j = 3555: u = 675 + 3555*1024 = 3640995, B = 2097213202, arrivals 85/196. -/
theorem cell9_arrivals :
    iter 85 2097213202 = 1 ∧ iter 196 18874918817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2097213202 ↔ P 18874918817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2097213202 ≠ iter k 18874918817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3555: u = 163 + 3555*2048 = 7280803, B = 4193742610, arrivals 178/308. -/
theorem cell10_arrivals :
    iter 178 4193742610 = 1 ∧ iter 308 37743683489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4193742610 ↔ P 37743683489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 307, value 2. -/
theorem cell10_meet : iter 307 4193742610 = iter 307 37743683489 := by
  decide +kernel
/-- Cell 11 at j = 3555: u = 1187 + 3555*4096 = 14562467, B = 8387981074, arrivals 179/136. -/
theorem cell11_arrivals :
    iter 179 8387981074 = 1 ∧ iter 136 75491829665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8387981074 ↔ P 75491829665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8387981074 ≠ iter k 75491829665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3555: u = 7331 + 3555*8192 = 29129891, B = 16778817298, arrivals 199/169. -/
theorem cell12_arrivals :
    iter 199 16778817298 = 1 ∧ iter 169 151009355681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16778817298 ↔ P 151009355681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16778817298 = iter 198 151009355681 := by
  decide +kernel
/-- Cell 13 at j = 3555: u = 3235 + 3555*16384 = 58248355, B = 33551052562, arrivals 219/322. -/
theorem cell13_arrivals :
    iter 219 33551052562 = 1 ∧ iter 322 301959473057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33551052562 ↔ P 301959473057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33551052562 ≠ iter k 301959473057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3555: u = 11427 + 3555*32768 = 116501667, B = 67104960274, arrivals 223/223. -/
theorem cell14_arrivals :
    iter 223 67104960274 = 1 ∧ iter 223 603944642465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67104960274 ↔ P 603944642465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 19195643. -/
theorem cell14_meet : iter 72 67104960274 = iter 72 603944642465 := by
  decide +kernel
/-- Cell 16 at j = 3555: u = 27811 + 3555*131072 = 465988771, B = 268409532178, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 268409532178 = 1 ∧ iter 165 2415685789601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268409532178 ↔ P 2415685789601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 797084516. -/
theorem cell16_meet : iter 29 268409532178 = iter 29 2415685789601 := by
  decide +kernel
/-- Cell 17 at j = 3555: u = 224419 + 3555*262144 = 932146339, B = 536916291346, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 536916291346 = 1 ∧ iter 212 4832246622113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536916291346 ↔ P 4832246622113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 314. -/
theorem cell17_meet : iter 186 536916291346 = iter 186 4832246622113 := by
  decide +kernel
/-- Cell 18 at j = 3555: u = 93347 + 3555*524288 = 1863937187, B = 1073627819794, arrivals 167/194. -/
theorem cell18_arrivals :
    iter 167 1073627819794 = 1 ∧ iter 194 9662650378145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073627819794 ↔ P 9662650378145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1073627819794 ≠ iter k 9662650378145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3555: u = 409824419 + 3555*452984832 = 1610770902179, B = 927804039655186, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 927804039655186 = 1 ∧ iter 218 8350236356896673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927804039655186 ↔ P 8350236356896673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 77579206724. -/
theorem cell28_meet : iter 50 927804039655186 = iter 50 8350236356896673 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3555: [0, 1, 4, 5, 9, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4095442 ≠ iter k 36858977 ∧
    iter k 8191378 ≠ iter k 73722401 ∧
    iter k 65536786 ≠ iter k 589831073 ∧
    iter k 131053330 ≠ iter k 1179479969 ∧
    iter k 2097213202 ≠ iter k 18874918817 ∧
    iter k 8387981074 ≠ iter k 75491829665 ∧
    iter k 33551052562 ≠ iter k 301959473057 ∧
    iter k 1073627819794 ≠ iter k 9662650378145 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3555
