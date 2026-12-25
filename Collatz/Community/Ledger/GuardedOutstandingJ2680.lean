set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2680.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2680, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2680 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2680.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2680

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










/-- Cell 0 at j = 2680: u = 0 + 2680*2 = 5360, B = 3087442, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 3087442 = 1 ∧ iter 109 27786977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3087442 ↔ P 27786977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 11. -/
theorem cell0_meet : iter 99 3087442 = iter 99 27786977 := by
  decide +kernel
/-- Cell 1 at j = 2680: u = 1 + 2680*4 = 10721, B = 6175378, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 6175378 = 1 ∧ iter 110 55578401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6175378 ↔ P 55578401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 33500. -/
theorem cell1_meet : iter 63 6175378 = iter 63 55578401 := by
  decide +kernel
/-- Cell 2 at j = 2680: u = 7 + 2680*8 = 21447, B = 12353554, arrivals 103/130. -/
theorem cell2_arrivals :
    iter 103 12353554 = 1 ∧ iter 130 111181985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12353554 ↔ P 111181985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12353554 ≠ iter k 111181985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2680: u = 11 + 2680*16 = 42891, B = 24705298, arrivals 131/150. -/
theorem cell3_arrivals :
    iter 131 24705298 = 1 ∧ iter 150 222347681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24705298 ↔ P 222347681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24705298 ≠ iter k 222347681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2680: u = 19 + 2680*32 = 85779, B = 49408786, arrivals 235/151. -/
theorem cell4_arrivals :
    iter 235 49408786 = 1 ∧ iter 151 444679073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49408786 ↔ P 444679073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 234, value 2. -/
theorem cell4_meet : iter 234 49408786 = iter 234 444679073 := by
  decide +kernel
/-- Cell 5 at j = 2680: u = 3 + 2680*64 = 171523, B = 98797330, arrivals 160/98. -/
theorem cell5_arrivals :
    iter 160 98797330 = 1 ∧ iter 98 889175969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98797330 ↔ P 889175969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 98797330 = iter 159 889175969 := by
  decide +kernel
/-- Cell 6 at j = 2680: u = 99 + 2680*128 = 343139, B = 197648146, arrivals 153/237. -/
theorem cell6_arrivals :
    iter 153 197648146 = 1 ∧ iter 237 1778833313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197648146 ↔ P 1778833313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 236, value 2. -/
theorem cell6_meet : iter 236 197648146 = iter 236 1778833313 := by
  decide +kernel
/-- Cell 7 at j = 2680: u = 35 + 2680*256 = 686115, B = 395202322, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 395202322 = 1 ∧ iter 143 3556820897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395202322 ↔ P 3556820897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39564857. -/
theorem cell7_meet : iter 16 395202322 = iter 16 3556820897 := by
  decide +kernel
/-- Cell 8 at j = 2680: u = 419 + 2680*512 = 1372579, B = 790605586, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 790605586 = 1 ∧ iter 155 7115450273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790605586 ↔ P 7115450273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 59362373. -/
theorem cell8_meet : iter 18 790605586 = iter 18 7115450273 := by
  decide +kernel
/-- Cell 9 at j = 2680: u = 675 + 2680*1024 = 2744995, B = 1581117202, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1581117202 = 1 ∧ iter 156 14230054817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1581117202 ↔ P 14230054817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 20. -/
theorem cell9_meet : iter 150 1581117202 = iter 150 14230054817 := by
  decide +kernel
/-- Cell 10 at j = 2680: u = 163 + 2680*2048 = 5488803, B = 3161550610, arrivals 119/165. -/
theorem cell10_arrivals :
    iter 119 3161550610 = 1 ∧ iter 165 28453955489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3161550610 ↔ P 28453955489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3161550610 = iter 164 28453955489 := by
  decide +kernel
/-- Cell 11 at j = 2680: u = 1187 + 2680*4096 = 10978467, B = 6323597074, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 6323597074 = 1 ∧ iter 101 56912373665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6323597074 ↔ P 56912373665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 79, value 524. -/
theorem cell11_meet : iter 79 6323597074 = iter 79 56912373665 := by
  decide +kernel
/-- Cell 12 at j = 2680: u = 7331 + 2680*8192 = 21961891, B = 12650049298, arrivals 167/167. -/
theorem cell12_arrivals :
    iter 167 12650049298 = 1 ∧ iter 167 113850443681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12650049298 ↔ P 113850443681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 89, value 181136. -/
theorem cell12_meet : iter 89 12650049298 = iter 89 113850443681 := by
  decide +kernel
/-- Cell 13 at j = 2680: u = 3235 + 2680*16384 = 43912355, B = 25293516562, arrivals 103/217. -/
theorem cell13_arrivals :
    iter 103 25293516562 = 1 ∧ iter 217 227641649057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25293516562 ↔ P 227641649057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 25293516562 = iter 216 227641649057 := by
  decide +kernel
/-- Cell 14 at j = 2680: u = 11427 + 2680*32768 = 87829667, B = 50589888274, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 50589888274 = 1 ∧ iter 188 455308994465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50589888274 ↔ P 455308994465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 301490. -/
theorem cell14_meet : iter 76 50589888274 = iter 76 455308994465 := by
  decide +kernel
/-- Cell 16 at j = 2680: u = 27811 + 2680*131072 = 351300771, B = 202349244178, arrivals 125/190. -/
theorem cell16_arrivals :
    iter 125 202349244178 = 1 ∧ iter 190 1821143197601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202349244178 ↔ P 1821143197601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 202349244178 ≠ iter k 1821143197601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2680: u = 224419 + 2680*262144 = 702770339, B = 404795715346, arrivals 164/248. -/
theorem cell17_arrivals :
    iter 164 404795715346 = 1 ∧ iter 248 3643161438113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404795715346 ↔ P 3643161438113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 404795715346 = iter 247 3643161438113 := by
  decide +kernel
/-- Cell 18 at j = 2680: u = 93347 + 2680*524288 = 1405185187, B = 809386667794, arrivals 111/192. -/
theorem cell18_arrivals :
    iter 111 809386667794 = 1 ∧ iter 192 7284480010145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809386667794 ↔ P 7284480010145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 809386667794 ≠ iter k 7284480010145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2680: u = 409824419 + 2680*452984832 = 1214409174179, B = 699499684327186, arrivals 319/151. -/
theorem cell28_arrivals :
    iter 319 699499684327186 = 1 ∧ iter 151 6295497158944673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699499684327186 ↔ P 6295497158944673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 318, value 2. -/
theorem cell28_meet : iter 318 699499684327186 = iter 318 6295497158944673 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2680: [2, 3, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12353554 ≠ iter k 111181985 ∧
    iter k 24705298 ≠ iter k 222347681 ∧
    iter k 202349244178 ≠ iter k 1821143197601 ∧
    iter k 809386667794 ≠ iter k 7284480010145 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2680
