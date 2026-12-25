set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1245.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1245, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1245 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1245.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1245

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










/-- Cell 0 at j = 1245: u = 0 + 1245*2 = 2490, B = 1434322, arrivals 54/119. -/
theorem cell0_arrivals :
    iter 54 1434322 = 1 ∧ iter 119 12908897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1434322 ↔ P 12908897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1434322 ≠ iter k 12908897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1245: u = 1 + 1245*4 = 4981, B = 2869138, arrivals 93/58. -/
theorem cell1_arrivals :
    iter 93 2869138 = 1 ∧ iter 58 25822241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2869138 ↔ P 25822241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2869138 ≠ iter k 25822241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1245: u = 7 + 1245*8 = 9967, B = 5741074, arrivals 140/159. -/
theorem cell2_arrivals :
    iter 140 5741074 = 1 ∧ iter 159 51669665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5741074 ↔ P 51669665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5741074 ≠ iter k 51669665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1245: u = 11 + 1245*16 = 19931, B = 11480338, arrivals 114/198. -/
theorem cell3_arrivals :
    iter 114 11480338 = 1 ∧ iter 198 103323041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11480338 ↔ P 103323041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 11480338 = iter 197 103323041 := by
  decide +kernel
/-- Cell 4 at j = 1245: u = 19 + 1245*32 = 39859, B = 22958866, arrivals 207/207. -/
theorem cell4_arrivals :
    iter 207 22958866 = 1 ∧ iter 207 206629793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22958866 ↔ P 206629793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 65, value 10379. -/
theorem cell4_meet : iter 65 22958866 = iter 65 206629793 := by
  decide +kernel
/-- Cell 5 at j = 1245: u = 3 + 1245*64 = 79683, B = 45897490, arrivals 97/162. -/
theorem cell5_arrivals :
    iter 97 45897490 = 1 ∧ iter 162 413077409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45897490 ↔ P 413077409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45897490 ≠ iter k 413077409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1245: u = 99 + 1245*128 = 159459, B = 91848466, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 91848466 = 1 ∧ iter 163 826636193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91848466 ↔ P 826636193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 436907. -/
theorem cell6_meet : iter 41 91848466 = iter 41 826636193 := by
  decide +kernel
/-- Cell 7 at j = 1245: u = 35 + 1245*256 = 318755, B = 183602962, arrivals 164/137. -/
theorem cell7_arrivals :
    iter 164 183602962 = 1 ∧ iter 137 1652426657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183602962 ↔ P 1652426657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 183602962 ≠ iter k 1652426657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1245: u = 419 + 1245*512 = 637859, B = 367406866, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 367406866 = 1 ∧ iter 165 3306661793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367406866 ↔ P 3306661793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 74, value 974. -/
theorem cell8_meet : iter 74 367406866 = iter 74 3306661793 := by
  decide +kernel
/-- Cell 9 at j = 1245: u = 675 + 1245*1024 = 1275555, B = 734719762, arrivals 158/139. -/
theorem cell9_arrivals :
    iter 158 734719762 = 1 ∧ iter 139 6612477857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734719762 ↔ P 6612477857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 734719762 ≠ iter k 6612477857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1245: u = 163 + 1245*2048 = 2549923, B = 1468755730, arrivals 167/205. -/
theorem cell10_arrivals :
    iter 167 1468755730 = 1 ∧ iter 205 13218801569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1468755730 ↔ P 13218801569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 1468755730 = iter 204 13218801569 := by
  decide +kernel
/-- Cell 11 at j = 1245: u = 1187 + 1245*4096 = 5100707, B = 2938007314, arrivals 130/176. -/
theorem cell11_arrivals :
    iter 130 2938007314 = 1 ∧ iter 176 26442065825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2938007314 ↔ P 26442065825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 2938007314 = iter 175 26442065825 := by
  decide +kernel
/-- Cell 12 at j = 1245: u = 7331 + 1245*8192 = 10206371, B = 5878869778, arrivals 131/142. -/
theorem cell12_arrivals :
    iter 131 5878869778 = 1 ∧ iter 142 52909828001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5878869778 ↔ P 52909828001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5878869778 ≠ iter k 52909828001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1245: u = 3235 + 1245*16384 = 20401315, B = 11751157522, arrivals 116/132. -/
theorem cell13_arrivals :
    iter 116 11751157522 = 1 ∧ iter 132 105760417697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11751157522 ↔ P 105760417697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 2. -/
theorem cell13_meet : iter 131 11751157522 = iter 131 105760417697 := by
  decide +kernel
/-- Cell 14 at j = 1245: u = 11427 + 1245*32768 = 40807587, B = 23505170194, arrivals 293/217. -/
theorem cell14_arrivals :
    iter 293 23505170194 = 1 ∧ iter 217 211546531745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23505170194 ↔ P 211546531745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 292, value 2. -/
theorem cell14_meet : iter 292 23505170194 = iter 292 211546531745 := by
  decide +kernel
/-- Cell 16 at j = 1245: u = 27811 + 1245*131072 = 163212451, B = 94010371858, arrivals 146/119. -/
theorem cell16_arrivals :
    iter 146 94010371858 = 1 ∧ iter 119 846093346721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94010371858 ↔ P 846093346721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 94010371858 ≠ iter k 846093346721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1245: u = 224419 + 1245*262144 = 326593699, B = 188117970706, arrivals 174/258. -/
theorem cell17_arrivals :
    iter 174 188117970706 = 1 ∧ iter 258 1693061736353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188117970706 ↔ P 1693061736353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 188117970706 = iter 257 1693061736353 := by
  decide +kernel
/-- Cell 18 at j = 1245: u = 93347 + 1245*524288 = 652831907, B = 376031178514, arrivals 121/213. -/
theorem cell18_arrivals :
    iter 121 376031178514 = 1 ∧ iter 213 3384280606625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376031178514 ↔ P 3384280606625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 376031178514 = iter 212 3384280606625 := by
  decide +kernel
/-- Cell 28 at j = 1245: u = 409824419 + 1245*452984832 = 564375940259, B = 325080541589266, arrivals 153/218. -/
theorem cell28_arrivals :
    iter 153 325080541589266 = 1 ∧ iter 218 2925724874303393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325080541589266 ↔ P 2925724874303393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 325080541589266 ≠ iter k 2925724874303393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1245: [0, 1, 2, 5, 7, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1434322 ≠ iter k 12908897 ∧
    iter k 2869138 ≠ iter k 25822241 ∧
    iter k 5741074 ≠ iter k 51669665 ∧
    iter k 45897490 ≠ iter k 413077409 ∧
    iter k 183602962 ≠ iter k 1652426657 ∧
    iter k 734719762 ≠ iter k 6612477857 ∧
    iter k 5878869778 ≠ iter k 52909828001 ∧
    iter k 94010371858 ≠ iter k 846093346721 ∧
    iter k 325080541589266 ≠ iter k 2925724874303393 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1245
