set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1885.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1885, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1885 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1885.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1885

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










/-- Cell 0 at j = 1885: u = 0 + 1885*2 = 3770, B = 2171602, arrivals 64/175. -/
theorem cell0_arrivals :
    iter 64 2171602 = 1 ∧ iter 175 19544417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2171602 ↔ P 19544417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2171602 ≠ iter k 19544417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1885: u = 1 + 1885*4 = 7541, B = 4343698, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 4343698 = 1 ∧ iter 81 39093281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4343698 ↔ P 39093281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 34868. -/
theorem cell1_meet : iter 45 4343698 = iter 45 39093281 := by
  decide +kernel
/-- Cell 2 at j = 1885: u = 7 + 1885*8 = 15087, B = 8690194, arrivals 139/112. -/
theorem cell2_arrivals :
    iter 139 8690194 = 1 ∧ iter 112 78211745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8690194 ↔ P 78211745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8690194 ≠ iter k 78211745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1885: u = 11 + 1885*16 = 30171, B = 17378578, arrivals 83/159. -/
theorem cell3_arrivals :
    iter 83 17378578 = 1 ∧ iter 159 156407201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17378578 ↔ P 156407201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17378578 = iter 158 156407201 := by
  decide +kernel
/-- Cell 4 at j = 1885: u = 19 + 1885*32 = 60339, B = 34755346, arrivals 122/152. -/
theorem cell4_arrivals :
    iter 122 34755346 = 1 ∧ iter 152 312798113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34755346 ↔ P 312798113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 34755346 = iter 151 312798113 := by
  decide +kernel
/-- Cell 5 at j = 1885: u = 3 + 1885*64 = 120643, B = 69490450, arrivals 226/123. -/
theorem cell5_arrivals :
    iter 226 69490450 = 1 ∧ iter 123 625414049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69490450 ↔ P 625414049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69490450 ≠ iter k 625414049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1885: u = 99 + 1885*128 = 241379, B = 139034386, arrivals 124/181. -/
theorem cell6_arrivals :
    iter 124 139034386 = 1 ∧ iter 181 1251309473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139034386 ↔ P 1251309473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 139034386 ≠ iter k 1251309473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1885: u = 35 + 1885*256 = 482595, B = 277974802, arrivals 125/182. -/
theorem cell7_arrivals :
    iter 125 277974802 = 1 ∧ iter 182 2501773217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277974802 ↔ P 2501773217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 277974802 ≠ iter k 2501773217 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1885: u = 419 + 1885*512 = 965539, B = 556150546, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 556150546 = 1 ∧ iter 126 5005354913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556150546 ↔ P 5005354913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 76, value 9944. -/
theorem cell8_meet : iter 76 556150546 = iter 76 5005354913 := by
  decide +kernel
/-- Cell 9 at j = 1885: u = 675 + 1885*1024 = 1930915, B = 1112207122, arrivals 249/146. -/
theorem cell9_arrivals :
    iter 249 1112207122 = 1 ∧ iter 146 10009864097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112207122 ↔ P 10009864097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1112207122 ≠ iter k 10009864097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1885: u = 163 + 1885*2048 = 3860643, B = 2223730450, arrivals 82/231. -/
theorem cell10_arrivals :
    iter 82 2223730450 = 1 ∧ iter 231 20013574049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2223730450 ↔ P 20013574049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2223730450 ≠ iter k 20013574049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1885: u = 1187 + 1885*4096 = 7722147, B = 4447956754, arrivals 129/129. -/
theorem cell11_arrivals :
    iter 129 4447956754 = 1 ∧ iter 129 40031610785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4447956754 ↔ P 40031610785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 100305164. -/
theorem cell11_meet : iter 34 4447956754 = iter 34 40031610785 := by
  decide +kernel
/-- Cell 12 at j = 1885: u = 7331 + 1885*8192 = 15449251, B = 8898768658, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 8898768658 = 1 ∧ iter 157 80088917921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8898768658 ↔ P 80088917921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 20364230. -/
theorem cell12_meet : iter 69 8898768658 = iter 69 80088917921 := by
  decide +kernel
/-- Cell 13 at j = 1885: u = 3235 + 1885*16384 = 30887075, B = 17790955282, arrivals 188/188. -/
theorem cell13_arrivals :
    iter 188 17790955282 = 1 ∧ iter 188 160118597537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17790955282 ↔ P 160118597537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 7933907. -/
theorem cell13_meet : iter 46 17790955282 = iter 46 160118597537 := by
  decide +kernel
/-- Cell 14 at j = 1885: u = 11427 + 1885*32768 = 61779107, B = 35584765714, arrivals 132/235. -/
theorem cell14_arrivals :
    iter 132 35584765714 = 1 ∧ iter 235 320262891425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35584765714 ↔ P 320262891425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35584765714 ≠ iter k 320262891425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1885: u = 27811 + 1885*131072 = 247098531, B = 142328753938, arrivals 153/191. -/
theorem cell16_arrivals :
    iter 153 142328753938 = 1 ∧ iter 191 1280958785441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142328753938 ↔ P 1280958785441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 142328753938 = iter 190 1280958785441 := by
  decide +kernel
/-- Cell 17 at j = 1885: u = 224419 + 1885*262144 = 494365859, B = 284754734866, arrivals 162/184. -/
theorem cell17_arrivals :
    iter 162 284754734866 = 1 ∧ iter 184 2562792613793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284754734866 ↔ P 2562792613793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 284754734866 = iter 183 2562792613793 := by
  decide +kernel
/-- Cell 18 at j = 1885: u = 93347 + 1885*524288 = 988376227, B = 569304706834, arrivals 147/220. -/
theorem cell18_arrivals :
    iter 147 569304706834 = 1 ∧ iter 220 5123742361505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569304706834 ↔ P 5123742361505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 569304706834 ≠ iter k 5123742361505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1885: u = 409824419 + 1885*452984832 = 854286232739, B = 492068870057746, arrivals 244/244. -/
theorem cell28_arrivals :
    iter 244 492068870057746 = 1 ∧ iter 244 4428619830519713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492068870057746 ↔ P 4428619830519713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 98, value 4587149. -/
theorem cell28_meet : iter 98 492068870057746 = iter 98 4428619830519713 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1885: [0, 2, 5, 6, 7, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2171602 ≠ iter k 19544417 ∧
    iter k 8690194 ≠ iter k 78211745 ∧
    iter k 69490450 ≠ iter k 625414049 ∧
    iter k 139034386 ≠ iter k 1251309473 ∧
    iter k 277974802 ≠ iter k 2501773217 ∧
    iter k 1112207122 ≠ iter k 10009864097 ∧
    iter k 2223730450 ≠ iter k 20013574049 ∧
    iter k 35584765714 ≠ iter k 320262891425 ∧
    iter k 569304706834 ≠ iter k 5123742361505 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1885
