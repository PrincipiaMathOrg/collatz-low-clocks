set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4135.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4135, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4135 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4135.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4135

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










/-- Cell 0 at j = 4135: u = 0 + 4135*2 = 8270, B = 4763602, arrivals 116/116. -/
theorem cell0_arrivals :
    iter 116 4763602 = 1 ∧ iter 116 42872417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4763602 ↔ P 42872417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 509267. -/
theorem cell0_meet : iter 27 4763602 = iter 27 42872417 := by
  decide +kernel
/-- Cell 1 at j = 4135: u = 1 + 4135*4 = 16541, B = 9527698, arrivals 166/101. -/
theorem cell1_arrivals :
    iter 166 9527698 = 1 ∧ iter 101 85749281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9527698 ↔ P 85749281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9527698 ≠ iter k 85749281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4135: u = 7 + 4135*8 = 33087, B = 19058194, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 19058194 = 1 ∧ iter 102 171523745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19058194 ↔ P 171523745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 1154. -/
theorem cell2_meet : iter 79 19058194 = iter 79 171523745 := by
  decide +kernel
/-- Cell 3 at j = 4135: u = 11 + 4135*16 = 66171, B = 38114578, arrivals 157/168. -/
theorem cell3_arrivals :
    iter 157 38114578 = 1 ∧ iter 168 343031201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38114578 ↔ P 343031201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38114578 ≠ iter k 343031201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4135: u = 19 + 4135*32 = 132339, B = 76227346, arrivals 131/177. -/
theorem cell4_arrivals :
    iter 131 76227346 = 1 ∧ iter 177 686046113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76227346 ↔ P 686046113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 76227346 = iter 176 686046113 := by
  decide +kernel
/-- Cell 5 at j = 4135: u = 3 + 4135*64 = 264643, B = 152434450, arrivals 197/216. -/
theorem cell5_arrivals :
    iter 197 152434450 = 1 ∧ iter 216 1371910049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152434450 ↔ P 1371910049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152434450 ≠ iter k 1371910049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4135: u = 99 + 4135*128 = 529379, B = 304922386, arrivals 160/103. -/
theorem cell6_arrivals :
    iter 160 304922386 = 1 ∧ iter 103 2744301473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304922386 ↔ P 2744301473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 304922386 ≠ iter k 2744301473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4135: u = 35 + 4135*256 = 1058595, B = 609750802, arrivals 180/172. -/
theorem cell7_arrivals :
    iter 180 609750802 = 1 ∧ iter 172 5487757217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609750802 ↔ P 5487757217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 609750802 = iter 179 5487757217 := by
  decide +kernel
/-- Cell 8 at j = 4135: u = 419 + 4135*512 = 2117539, B = 1219702546, arrivals 135/127. -/
theorem cell8_arrivals :
    iter 135 1219702546 = 1 ∧ iter 127 10977322913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219702546 ↔ P 10977322913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 1219702546 = iter 134 10977322913 := by
  decide +kernel
/-- Cell 9 at j = 4135: u = 675 + 4135*1024 = 4234915, B = 2439311122, arrivals 109/163. -/
theorem cell9_arrivals :
    iter 109 2439311122 = 1 ∧ iter 163 21953800097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2439311122 ↔ P 21953800097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2439311122 = iter 162 21953800097 := by
  decide +kernel
/-- Cell 10 at j = 4135: u = 163 + 4135*2048 = 8468643, B = 4877938450, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 4877938450 = 1 ∧ iter 126 43901446049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4877938450 ↔ P 43901446049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 86, value 767. -/
theorem cell10_meet : iter 86 4877938450 = iter 86 43901446049 := by
  decide +kernel
/-- Cell 11 at j = 4135: u = 1187 + 4135*4096 = 16938147, B = 9756372754, arrivals 127/111. -/
theorem cell11_arrivals :
    iter 127 9756372754 = 1 ∧ iter 111 87807354785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9756372754 ↔ P 87807354785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 2. -/
theorem cell11_meet : iter 126 9756372754 = iter 126 87807354785 := by
  decide +kernel
/-- Cell 12 at j = 4135: u = 7331 + 4135*8192 = 33881251, B = 19515600658, arrivals 112/242. -/
theorem cell12_arrivals :
    iter 112 19515600658 = 1 ∧ iter 242 175640405921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19515600658 ↔ P 175640405921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 19515600658 = iter 241 175640405921 := by
  decide +kernel
/-- Cell 13 at j = 4135: u = 3235 + 4135*16384 = 67751075, B = 39024619282, arrivals 186/167. -/
theorem cell13_arrivals :
    iter 186 39024619282 = 1 ∧ iter 167 351221573537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39024619282 ↔ P 351221573537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39024619282 ≠ iter k 351221573537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4135: u = 11427 + 4135*32768 = 135507107, B = 78052093714, arrivals 233/187. -/
theorem cell14_arrivals :
    iter 233 78052093714 = 1 ∧ iter 187 702468843425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78052093714 ↔ P 702468843425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 78052093714 = iter 232 702468843425 := by
  decide +kernel
/-- Cell 16 at j = 4135: u = 27811 + 4135*131072 = 542010531, B = 312198065938, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 312198065938 = 1 ∧ iter 181 2809782593441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312198065938 ↔ P 2809782593441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 463560743. -/
theorem cell16_meet : iter 30 312198065938 = iter 30 2809782593441 := by
  decide +kernel
/-- Cell 17 at j = 4135: u = 224419 + 4135*262144 = 1084189859, B = 624493358866, arrivals 209/171. -/
theorem cell17_arrivals :
    iter 209 624493358866 = 1 ∧ iter 171 5620440229793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624493358866 ↔ P 5620440229793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 624493358866 = iter 208 5620440229793 := by
  decide +kernel
/-- Cell 18 at j = 4135: u = 93347 + 4135*524288 = 2168024227, B = 1248781954834, arrivals 145/191. -/
theorem cell18_arrivals :
    iter 145 1248781954834 = 1 ∧ iter 191 11239037593505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248781954834 ↔ P 11239037593505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1248781954834 = iter 190 11239037593505 := by
  decide +kernel
/-- Cell 28 at j = 4135: u = 409824419 + 4135*452984832 = 1873502104739, B = 1079137212329746, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 1079137212329746 = 1 ∧ iter 253 9712234910967713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079137212329746 ↔ P 9712234910967713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 50756103101. -/
theorem cell28_meet : iter 54 1079137212329746 = iter 54 9712234910967713 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4135: [1, 3, 5, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9527698 ≠ iter k 85749281 ∧
    iter k 38114578 ≠ iter k 343031201 ∧
    iter k 152434450 ≠ iter k 1371910049 ∧
    iter k 304922386 ≠ iter k 2744301473 ∧
    iter k 39024619282 ≠ iter k 351221573537 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4135
