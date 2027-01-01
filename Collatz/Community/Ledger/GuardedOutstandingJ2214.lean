set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2214.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2214, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2214 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2214.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2214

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










/-- Cell 0 at j = 2214: u = 0 + 2214*2 = 4428, B = 2550610, arrivals 123/88. -/
theorem cell0_arrivals :
    iter 123 2550610 = 1 ∧ iter 88 22955489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2550610 ↔ P 22955489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2550610 ≠ iter k 22955489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2214: u = 1 + 2214*4 = 8857, B = 5101714, arrivals 86/62. -/
theorem cell1_arrivals :
    iter 86 5101714 = 1 ∧ iter 62 45915425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5101714 ↔ P 45915425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 2. -/
theorem cell1_meet : iter 85 5101714 = iter 85 45915425 := by
  decide +kernel
/-- Cell 2 at j = 2214: u = 7 + 2214*8 = 17719, B = 10206226, arrivals 87/201. -/
theorem cell2_arrivals :
    iter 87 10206226 = 1 ∧ iter 201 91856033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10206226 ↔ P 91856033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 200, value 2. -/
theorem cell2_meet : iter 200 10206226 = iter 200 91856033 := by
  decide +kernel
/-- Cell 3 at j = 2214: u = 11 + 2214*16 = 35435, B = 20410642, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 20410642 = 1 ∧ iter 172 183695777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20410642 ↔ P 183695777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 1553438. -/
theorem cell3_meet : iter 37 20410642 = iter 37 183695777 := by
  decide +kernel
/-- Cell 4 at j = 2214: u = 19 + 2214*32 = 70867, B = 40819474, arrivals 127/89. -/
theorem cell4_arrivals :
    iter 127 40819474 = 1 ∧ iter 89 367375265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40819474 ↔ P 367375265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 40819474 = iter 126 367375265 := by
  decide +kernel
/-- Cell 5 at j = 2214: u = 3 + 2214*64 = 141699, B = 81618706, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 81618706 = 1 ∧ iter 158 734568353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81618706 ↔ P 734568353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 10341533. -/
theorem cell5_meet : iter 22 81618706 = iter 22 734568353 := by
  decide +kernel
/-- Cell 6 at j = 2214: u = 99 + 2214*128 = 283491, B = 163290898, arrivals 167/94. -/
theorem cell6_arrivals :
    iter 167 163290898 = 1 ∧ iter 94 1469618081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163290898 ↔ P 1469618081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 163290898 ≠ iter k 1469618081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2214: u = 35 + 2214*256 = 566819, B = 326487826, arrivals 130/68. -/
theorem cell7_arrivals :
    iter 130 326487826 = 1 ∧ iter 68 2938390433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326487826 ↔ P 2938390433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 129, value 2. -/
theorem cell7_meet : iter 129 326487826 = iter 129 2938390433 := by
  decide +kernel
/-- Cell 8 at j = 2214: u = 419 + 2214*512 = 1133987, B = 653176594, arrivals 215/96. -/
theorem cell8_arrivals :
    iter 215 653176594 = 1 ∧ iter 96 5878589345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653176594 ↔ P 5878589345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 653176594 ≠ iter k 5878589345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2214: u = 675 + 2214*1024 = 2267811, B = 1306259218, arrivals 132/162. -/
theorem cell9_arrivals :
    iter 132 1306259218 = 1 ∧ iter 162 11756332961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1306259218 ↔ P 11756332961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1306259218 = iter 161 11756332961 := by
  decide +kernel
/-- Cell 10 at j = 2214: u = 163 + 2214*2048 = 4534435, B = 2611834642, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 2611834642 = 1 ∧ iter 133 23506511777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2611834642 ↔ P 23506511777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 106, value 209. -/
theorem cell10_meet : iter 106 2611834642 = iter 106 23506511777 := by
  decide +kernel
/-- Cell 11 at j = 2214: u = 1187 + 2214*4096 = 9069731, B = 5224165138, arrivals 172/145. -/
theorem cell11_arrivals :
    iter 172 5224165138 = 1 ∧ iter 145 47017486241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5224165138 ↔ P 47017486241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5224165138 ≠ iter k 47017486241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2214: u = 7331 + 2214*8192 = 18144419, B = 10451185426, arrivals 173/211. -/
theorem cell12_arrivals :
    iter 173 10451185426 = 1 ∧ iter 211 94060668833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10451185426 ↔ P 94060668833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 10451185426 = iter 210 94060668833 := by
  decide +kernel
/-- Cell 13 at j = 2214: u = 3235 + 2214*16384 = 36277411, B = 20895788818, arrivals 147/266. -/
theorem cell13_arrivals :
    iter 147 20895788818 = 1 ∧ iter 266 188062099361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20895788818 ↔ P 188062099361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20895788818 ≠ iter k 188062099361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2214: u = 11427 + 2214*32768 = 72559779, B = 41794432786, arrivals 137/102. -/
theorem cell14_arrivals :
    iter 137 41794432786 = 1 ∧ iter 102 376149895073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41794432786 ↔ P 376149895073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41794432786 ≠ iter k 376149895073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2214: u = 27811 + 2214*131072 = 290221219, B = 167167422226, arrivals 196/158. -/
theorem cell16_arrivals :
    iter 196 167167422226 = 1 ∧ iter 158 1504506800033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167167422226 ↔ P 1504506800033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 167167422226 = iter 195 1504506800033 := by
  decide +kernel
/-- Cell 17 at j = 2214: u = 224419 + 2214*262144 = 580611235, B = 334432071442, arrivals 178/243. -/
theorem cell17_arrivals :
    iter 178 334432071442 = 1 ∧ iter 243 3009888642977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334432071442 ↔ P 3009888642977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 334432071442 ≠ iter k 3009888642977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2214: u = 93347 + 2214*524288 = 1160866979, B = 668659379986, arrivals 225/244. -/
theorem cell18_arrivals :
    iter 225 668659379986 = 1 ∧ iter 244 6017934419873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668659379986 ↔ P 6017934419873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 668659379986 ≠ iter k 6017934419873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2214: u = 409824419 + 2214*452984832 = 1003318242467, B = 577911307661074, arrivals 249/325. -/
theorem cell28_arrivals :
    iter 249 577911307661074 = 1 ∧ iter 325 5201201768949665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577911307661074 ↔ P 5201201768949665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 324, value 2. -/
theorem cell28_meet : iter 324 577911307661074 = iter 324 5201201768949665 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2214: [0, 6, 8, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2550610 ≠ iter k 22955489 ∧
    iter k 163290898 ≠ iter k 1469618081 ∧
    iter k 653176594 ≠ iter k 5878589345 ∧
    iter k 5224165138 ≠ iter k 47017486241 ∧
    iter k 20895788818 ≠ iter k 188062099361 ∧
    iter k 41794432786 ≠ iter k 376149895073 ∧
    iter k 334432071442 ≠ iter k 3009888642977 ∧
    iter k 668659379986 ≠ iter k 6017934419873 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2214
