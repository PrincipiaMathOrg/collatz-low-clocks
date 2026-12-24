set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2174.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2174, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2174 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2174.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2174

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










/-- Cell 0 at j = 2174: u = 0 + 2174*2 = 4348, B = 2504530, arrivals 123/191. -/
theorem cell0_arrivals :
    iter 123 2504530 = 1 ∧ iter 191 22540769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2504530 ↔ P 22540769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 190, value 2. -/
theorem cell0_meet : iter 190 2504530 = iter 190 22540769 := by
  decide +kernel
/-- Cell 1 at j = 2174: u = 1 + 2174*4 = 8697, B = 5009554, arrivals 135/124. -/
theorem cell1_arrivals :
    iter 135 5009554 = 1 ∧ iter 124 45085985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5009554 ↔ P 45085985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5009554 ≠ iter k 45085985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2174: u = 7 + 2174*8 = 17399, B = 10021906, arrivals 125/117. -/
theorem cell2_arrivals :
    iter 125 10021906 = 1 ∧ iter 117 90197153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10021906 ↔ P 90197153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 10021906 = iter 124 90197153 := by
  decide +kernel
/-- Cell 3 at j = 2174: u = 11 + 2174*16 = 34795, B = 20042002, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 20042002 = 1 ∧ iter 94 180378017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20042002 ↔ P 180378017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 144956. -/
theorem cell3_meet : iter 61 20042002 = iter 61 180378017 := by
  decide +kernel
/-- Cell 4 at j = 2174: u = 19 + 2174*32 = 69587, B = 40082194, arrivals 127/81. -/
theorem cell4_arrivals :
    iter 127 40082194 = 1 ∧ iter 81 360739745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40082194 ↔ P 360739745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 40082194 = iter 126 360739745 := by
  decide +kernel
/-- Cell 5 at j = 2174: u = 3 + 2174*64 = 139139, B = 80144146, arrivals 120/128. -/
theorem cell5_arrivals :
    iter 120 80144146 = 1 ∧ iter 128 721297313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80144146 ↔ P 721297313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 80144146 = iter 127 721297313 := by
  decide +kernel
/-- Cell 6 at j = 2174: u = 99 + 2174*128 = 278371, B = 160341778, arrivals 129/121. -/
theorem cell6_arrivals :
    iter 129 160341778 = 1 ∧ iter 121 1443076001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160341778 ↔ P 1443076001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 160341778 = iter 128 1443076001 := by
  decide +kernel
/-- Cell 7 at j = 2174: u = 35 + 2174*256 = 556579, B = 320589586, arrivals 130/141. -/
theorem cell7_arrivals :
    iter 130 320589586 = 1 ∧ iter 141 2885306273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320589586 ↔ P 2885306273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 320589586 ≠ iter k 2885306273 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2174: u = 419 + 2174*512 = 1113507, B = 641380114, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 641380114 = 1 ∧ iter 99 5772421025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641380114 ↔ P 5772421025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 72236738. -/
theorem cell8_meet : iter 19 641380114 = iter 19 5772421025 := by
  decide +kernel
/-- Cell 9 at j = 2174: u = 675 + 2174*1024 = 2226851, B = 1282666258, arrivals 124/273. -/
theorem cell9_arrivals :
    iter 124 1282666258 = 1 ∧ iter 273 11543996321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1282666258 ↔ P 11543996321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1282666258 ≠ iter k 11543996321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2174: u = 163 + 2174*2048 = 4452515, B = 2564648722, arrivals 117/209. -/
theorem cell10_arrivals :
    iter 117 2564648722 = 1 ∧ iter 209 23081838497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2564648722 ↔ P 23081838497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 2564648722 = iter 208 23081838497 := by
  decide +kernel
/-- Cell 11 at j = 2174: u = 1187 + 2174*4096 = 8905891, B = 5129793298, arrivals 126/145. -/
theorem cell11_arrivals :
    iter 126 5129793298 = 1 ∧ iter 145 46168139681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5129793298 ↔ P 46168139681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5129793298 ≠ iter k 46168139681 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2174: u = 7331 + 2174*8192 = 17816739, B = 10262441746, arrivals 135/89. -/
theorem cell12_arrivals :
    iter 135 10262441746 = 1 ∧ iter 89 92361975713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10262441746 ↔ P 92361975713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 10262441746 = iter 134 92361975713 := by
  decide +kernel
/-- Cell 13 at j = 2174: u = 3235 + 2174*16384 = 35622051, B = 20518301458, arrivals 296/193. -/
theorem cell13_arrivals :
    iter 296 20518301458 = 1 ∧ iter 193 184664713121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20518301458 ↔ P 184664713121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20518301458 ≠ iter k 184664713121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2174: u = 11427 + 2174*32768 = 71249059, B = 41039458066, arrivals 175/175. -/
theorem cell14_arrivals :
    iter 175 41039458066 = 1 ∧ iter 175 369355122593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41039458066 ↔ P 369355122593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 1930250. -/
theorem cell14_meet : iter 54 41039458066 = iter 54 369355122593 := by
  decide +kernel
/-- Cell 16 at j = 2174: u = 27811 + 2174*131072 = 284978339, B = 164147523346, arrivals 207/207. -/
theorem cell16_arrivals :
    iter 207 164147523346 = 1 ∧ iter 207 1477327710113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164147523346 ↔ P 1477327710113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 154236026. -/
theorem cell16_meet : iter 37 164147523346 = iter 37 1477327710113 := by
  decide +kernel
/-- Cell 17 at j = 2174: u = 224419 + 2174*262144 = 570125475, B = 328392273682, arrivals 108/281. -/
theorem cell17_arrivals :
    iter 108 328392273682 = 1 ∧ iter 281 2955530463137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328392273682 ↔ P 2955530463137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 328392273682 ≠ iter k 2955530463137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2174: u = 93347 + 2174*524288 = 1139895459, B = 656579784466, arrivals 133/209. -/
theorem cell18_arrivals :
    iter 133 656579784466 = 1 ∧ iter 209 5909218060193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656579784466 ↔ P 5909218060193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 656579784466 = iter 208 5909218060193 := by
  decide +kernel
/-- Cell 28 at j = 2174: u = 409824419 + 2174*452984832 = 985198849187, B = 567474537131794, arrivals 184/214. -/
theorem cell28_arrivals :
    iter 184 567474537131794 = 1 ∧ iter 214 5107270834186145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567474537131794 ↔ P 5107270834186145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 567474537131794 = iter 213 5107270834186145 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2174: [1, 7, 9, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5009554 ≠ iter k 45085985 ∧
    iter k 320589586 ≠ iter k 2885306273 ∧
    iter k 1282666258 ≠ iter k 11543996321 ∧
    iter k 5129793298 ≠ iter k 46168139681 ∧
    iter k 20518301458 ≠ iter k 184664713121 ∧
    iter k 328392273682 ≠ iter k 2955530463137 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2174
