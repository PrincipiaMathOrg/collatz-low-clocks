set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3174.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3174, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3174 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3174.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3174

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










/-- Cell 0 at j = 3174: u = 0 + 3174*2 = 6348, B = 3656530, arrivals 152/160. -/
theorem cell0_arrivals :
    iter 152 3656530 = 1 ∧ iter 160 32908769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3656530 ↔ P 32908769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3656530 = iter 159 32908769 := by
  decide +kernel
/-- Cell 1 at j = 3174: u = 1 + 3174*4 = 12697, B = 7313554, arrivals 172/134. -/
theorem cell1_arrivals :
    iter 172 7313554 = 1 ∧ iter 134 65821985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7313554 ↔ P 65821985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7313554 = iter 171 65821985 := by
  decide +kernel
/-- Cell 2 at j = 3174: u = 7 + 3174*8 = 25399, B = 14629906, arrivals 62/146. -/
theorem cell2_arrivals :
    iter 62 14629906 = 1 ∧ iter 146 131669153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14629906 ↔ P 131669153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 14629906 = iter 145 131669153 := by
  decide +kernel
/-- Cell 3 at j = 3174: u = 11 + 3174*16 = 50795, B = 29258002, arrivals 136/117. -/
theorem cell3_arrivals :
    iter 136 29258002 = 1 ∧ iter 117 263322017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29258002 ↔ P 263322017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29258002 ≠ iter k 263322017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3174: u = 19 + 3174*32 = 101587, B = 58514194, arrivals 175/202. -/
theorem cell4_arrivals :
    iter 175 58514194 = 1 ∧ iter 202 526627745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58514194 ↔ P 526627745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58514194 ≠ iter k 526627745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3174: u = 3 + 3174*64 = 203139, B = 117008146, arrivals 103/165. -/
theorem cell5_arrivals :
    iter 103 117008146 = 1 ∧ iter 165 1053073313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117008146 ↔ P 1053073313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 117008146 = iter 164 1053073313 := by
  decide +kernel
/-- Cell 6 at j = 3174: u = 99 + 3174*128 = 406371, B = 234069778, arrivals 120/134. -/
theorem cell6_arrivals :
    iter 120 234069778 = 1 ∧ iter 134 2106628001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234069778 ↔ P 2106628001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 234069778 = iter 133 2106628001 := by
  decide +kernel
/-- Cell 7 at j = 3174: u = 35 + 3174*256 = 812579, B = 468045586, arrivals 159/178. -/
theorem cell7_arrivals :
    iter 159 468045586 = 1 ∧ iter 178 4212410273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468045586 ↔ P 4212410273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 468045586 ≠ iter k 4212410273 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3174: u = 419 + 3174*512 = 1625507, B = 936292114, arrivals 136/133. -/
theorem cell8_arrivals :
    iter 136 936292114 = 1 ∧ iter 133 8426629025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936292114 ↔ P 8426629025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 936292114 ≠ iter k 8426629025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3174: u = 675 + 3174*1024 = 3250851, B = 1872490258, arrivals 234/153. -/
theorem cell9_arrivals :
    iter 234 1872490258 = 1 ∧ iter 153 16852412321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1872490258 ↔ P 16852412321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1872490258 ≠ iter k 16852412321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3174: u = 163 + 3174*2048 = 6500515, B = 3744296722, arrivals 162/170. -/
theorem cell10_arrivals :
    iter 162 3744296722 = 1 ∧ iter 170 33698670497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3744296722 ↔ P 33698670497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3744296722 = iter 169 33698670497 := by
  decide +kernel
/-- Cell 11 at j = 3174: u = 1187 + 3174*4096 = 13001891, B = 7489089298, arrivals 247/125. -/
theorem cell11_arrivals :
    iter 247 7489089298 = 1 ∧ iter 125 67401803681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7489089298 ↔ P 67401803681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 246, value 2. -/
theorem cell11_meet : iter 246 7489089298 = iter 246 67401803681 := by
  decide +kernel
/-- Cell 12 at j = 3174: u = 7331 + 3174*8192 = 26008739, B = 14981033746, arrivals 156/183. -/
theorem cell12_arrivals :
    iter 156 14981033746 = 1 ∧ iter 183 134829303713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14981033746 ↔ P 134829303713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14981033746 ≠ iter k 134829303713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3174: u = 3235 + 3174*16384 = 52006051, B = 29955485458, arrivals 173/184. -/
theorem cell13_arrivals :
    iter 173 29955485458 = 1 ∧ iter 184 269599369121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29955485458 ↔ P 269599369121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29955485458 ≠ iter k 269599369121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3174: u = 11427 + 3174*32768 = 104017059, B = 59913826066, arrivals 112/128. -/
theorem cell14_arrivals :
    iter 112 59913826066 = 1 ∧ iter 128 539224434593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59913826066 ↔ P 539224434593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 127, value 2. -/
theorem cell14_meet : iter 127 59913826066 = iter 127 539224434593 := by
  decide +kernel
/-- Cell 16 at j = 3174: u = 27811 + 3174*131072 = 416050339, B = 239644995346, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 239644995346 = 1 ∧ iter 114 2156804958113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239644995346 ↔ P 2156804958113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 135257456. -/
theorem cell16_meet : iter 52 239644995346 = iter 52 2156804958113 := by
  decide +kernel
/-- Cell 17 at j = 3174: u = 224419 + 3174*262144 = 832269475, B = 479387217682, arrivals 142/131. -/
theorem cell17_arrivals :
    iter 142 479387217682 = 1 ∧ iter 131 4314484959137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479387217682 ↔ P 4314484959137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 479387217682 ≠ iter k 4314484959137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3174: u = 93347 + 3174*524288 = 1664183459, B = 958569672466, arrivals 116/235. -/
theorem cell18_arrivals :
    iter 116 958569672466 = 1 ∧ iter 235 8627127052193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958569672466 ↔ P 8627127052193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 958569672466 ≠ iter k 8627127052193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3174: u = 409824419 + 3174*452984832 = 1438183681187, B = 828393800363794, arrivals 167/232. -/
theorem cell28_arrivals :
    iter 167 828393800363794 = 1 ∧ iter 232 7455544203274145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828393800363794 ↔ P 7455544203274145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 828393800363794 ≠ iter k 7455544203274145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3174: [3, 4, 7, 8, 9, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29258002 ≠ iter k 263322017 ∧
    iter k 58514194 ≠ iter k 526627745 ∧
    iter k 468045586 ≠ iter k 4212410273 ∧
    iter k 936292114 ≠ iter k 8426629025 ∧
    iter k 1872490258 ≠ iter k 16852412321 ∧
    iter k 14981033746 ≠ iter k 134829303713 ∧
    iter k 29955485458 ≠ iter k 269599369121 ∧
    iter k 479387217682 ≠ iter k 4314484959137 ∧
    iter k 958569672466 ≠ iter k 8627127052193 ∧
    iter k 828393800363794 ≠ iter k 7455544203274145 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3174
