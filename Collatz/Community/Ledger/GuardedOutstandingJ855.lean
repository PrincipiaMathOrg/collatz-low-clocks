set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 855.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 855, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 855 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 855.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ855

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










/-- Cell 0 at j = 855: u = 0 + 855*2 = 1710, B = 985042, arrivals 120/120. -/
theorem cell0_arrivals :
    iter 120 985042 = 1 ∧ iter 120 8865377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985042 ↔ P 8865377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 47. -/
theorem cell0_meet : iter 54 985042 = iter 54 8865377 := by
  decide +kernel
/-- Cell 1 at j = 855: u = 1 + 855*4 = 3421, B = 1970578, arrivals 48/140. -/
theorem cell1_arrivals :
    iter 48 1970578 = 1 ∧ iter 140 17735201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1970578 ↔ P 17735201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 1970578 = iter 139 17735201 := by
  decide +kernel
/-- Cell 2 at j = 855: u = 7 + 855*8 = 6847, B = 3943954, arrivals 114/122. -/
theorem cell2_arrivals :
    iter 114 3943954 = 1 ∧ iter 122 35495585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3943954 ↔ P 35495585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 3943954 = iter 121 35495585 := by
  decide +kernel
/-- Cell 3 at j = 855: u = 11 + 855*16 = 13691, B = 7886098, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 7886098 = 1 ∧ iter 99 70974881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7886098 ↔ P 70974881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 1505. -/
theorem cell3_meet : iter 71 7886098 = iter 71 70974881 := by
  decide +kernel
/-- Cell 4 at j = 855: u = 19 + 855*32 = 27379, B = 15770386, arrivals 100/116. -/
theorem cell4_arrivals :
    iter 100 15770386 = 1 ∧ iter 116 141933473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15770386 ↔ P 141933473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 15770386 = iter 115 141933473 := by
  decide +kernel
/-- Cell 5 at j = 855: u = 3 + 855*64 = 54723, B = 31520530, arrivals 239/133. -/
theorem cell5_arrivals :
    iter 239 31520530 = 1 ∧ iter 133 283684769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31520530 ↔ P 283684769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 238, value 2. -/
theorem cell5_meet : iter 238 31520530 = iter 238 283684769 := by
  decide +kernel
/-- Cell 6 at j = 855: u = 99 + 855*128 = 109539, B = 63094546, arrivals 164/145. -/
theorem cell6_arrivals :
    iter 164 63094546 = 1 ∧ iter 145 567850913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63094546 ↔ P 567850913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 63094546 ≠ iter k 567850913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 855: u = 35 + 855*256 = 218915, B = 126095122, arrivals 103/165. -/
theorem cell7_arrivals :
    iter 103 126095122 = 1 ∧ iter 165 1134856097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126095122 ↔ P 1134856097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 126095122 = iter 164 1134856097 := by
  decide +kernel
/-- Cell 8 at j = 855: u = 419 + 855*512 = 438179, B = 252391186, arrivals 147/104. -/
theorem cell8_arrivals :
    iter 147 252391186 = 1 ∧ iter 104 2271520673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252391186 ↔ P 2271520673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 252391186 ≠ iter k 2271520673 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 855: u = 675 + 855*1024 = 876195, B = 504688402, arrivals 148/56. -/
theorem cell9_arrivals :
    iter 148 504688402 = 1 ∧ iter 56 4542195617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504688402 ↔ P 4542195617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 504688402 = iter 147 4542195617 := by
  decide +kernel
/-- Cell 10 at j = 855: u = 163 + 855*2048 = 1751203, B = 1008693010, arrivals 138/168. -/
theorem cell10_arrivals :
    iter 138 1008693010 = 1 ∧ iter 168 9078237089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008693010 ↔ P 9078237089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 1008693010 = iter 167 9078237089 := by
  decide +kernel
/-- Cell 11 at j = 855: u = 1187 + 855*4096 = 3503267, B = 2017881874, arrivals 150/131. -/
theorem cell11_arrivals :
    iter 150 2017881874 = 1 ∧ iter 131 18160936865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2017881874 ↔ P 18160936865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2017881874 ≠ iter k 18160936865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 855: u = 7331 + 855*8192 = 7011491, B = 4038618898, arrivals 197/113. -/
theorem cell12_arrivals :
    iter 197 4038618898 = 1 ∧ iter 113 36347570081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4038618898 ↔ P 36347570081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 4038618898 = iter 196 36347570081 := by
  decide +kernel
/-- Cell 13 at j = 855: u = 3235 + 855*16384 = 14011555, B = 8070655762, arrivals 141/182. -/
theorem cell13_arrivals :
    iter 141 8070655762 = 1 ∧ iter 182 72635901857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8070655762 ↔ P 72635901857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8070655762 ≠ iter k 72635901857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 855: u = 11427 + 855*32768 = 28028067, B = 16144166674, arrivals 183/153. -/
theorem cell14_arrivals :
    iter 183 16144166674 = 1 ∧ iter 153 145297500065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16144166674 ↔ P 145297500065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 16144166674 = iter 182 145297500065 := by
  decide +kernel
/-- Cell 16 at j = 855: u = 27811 + 855*131072 = 112094371, B = 64566357778, arrivals 174/196. -/
theorem cell16_arrivals :
    iter 174 64566357778 = 1 ∧ iter 196 581097220001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64566357778 ↔ P 581097220001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 64566357778 = iter 195 581097220001 := by
  decide +kernel
/-- Cell 17 at j = 855: u = 224419 + 855*262144 = 224357539, B = 129229942546, arrivals 99/183. -/
theorem cell17_arrivals :
    iter 99 129229942546 = 1 ∧ iter 183 1163069482913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129229942546 ↔ P 1163069482913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 129229942546 = iter 182 1163069482913 := by
  decide +kernel
/-- Cell 18 at j = 855: u = 93347 + 855*524288 = 448359587, B = 258255122194, arrivals 287/287. -/
theorem cell18_arrivals :
    iter 287 258255122194 = 1 ∧ iter 287 2324296099745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258255122194 ↔ P 2324296099745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 1631. -/
theorem cell18_meet : iter 200 258255122194 = iter 200 2324296099745 := by
  decide +kernel
/-- Cell 28 at j = 855: u = 409824419 + 855*452984832 = 387711855779, B = 223322028928786, arrivals 292/292. -/
theorem cell28_arrivals :
    iter 292 223322028928786 = 1 ∧ iter 292 2009898260359073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223322028928786 ↔ P 2009898260359073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 78689053820. -/
theorem cell28_meet : iter 40 223322028928786 = iter 40 2009898260359073 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 855: [6, 8, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 63094546 ≠ iter k 567850913 ∧
    iter k 252391186 ≠ iter k 2271520673 ∧
    iter k 2017881874 ≠ iter k 18160936865 ∧
    iter k 8070655762 ≠ iter k 72635901857 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ855
