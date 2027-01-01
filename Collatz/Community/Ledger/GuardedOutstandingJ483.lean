set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 483.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 483, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 483 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 483.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ483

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










/-- Cell 0 at j = 483: u = 0 + 483*2 = 966, B = 556498, arrivals 62/59. -/
theorem cell0_arrivals :
    iter 62 556498 = 1 ∧ iter 59 5008481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556498 ↔ P 5008481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 556498 ≠ iter k 5008481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 483: u = 1 + 483*4 = 1933, B = 1113490, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 1113490 = 1 ∧ iter 79 10021409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113490 ↔ P 10021409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 4961. -/
theorem cell1_meet : iter 30 1113490 = iter 30 10021409 := by
  decide +kernel
/-- Cell 2 at j = 483: u = 7 + 483*8 = 3871, B = 2229778, arrivals 99/80. -/
theorem cell2_arrivals :
    iter 99 2229778 = 1 ∧ iter 80 20068001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2229778 ↔ P 20068001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2229778 ≠ iter k 20068001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 483: u = 11 + 483*16 = 7739, B = 4457746, arrivals 65/127. -/
theorem cell3_arrivals :
    iter 65 4457746 = 1 ∧ iter 127 40119713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4457746 ↔ P 40119713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 4457746 = iter 126 40119713 := by
  decide +kernel
/-- Cell 4 at j = 483: u = 19 + 483*32 = 15475, B = 8913682, arrivals 63/128. -/
theorem cell4_arrivals :
    iter 63 8913682 = 1 ∧ iter 128 80223137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8913682 ↔ P 80223137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8913682 ≠ iter k 80223137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 483: u = 3 + 483*64 = 30915, B = 17807122, arrivals 167/97. -/
theorem cell5_arrivals :
    iter 167 17807122 = 1 ∧ iter 97 160264097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17807122 ↔ P 160264097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 17807122 = iter 166 160264097 := by
  decide +kernel
/-- Cell 6 at j = 483: u = 99 + 483*128 = 61923, B = 35667730, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 35667730 = 1 ∧ iter 130 321009569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35667730 ↔ P 321009569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 692. -/
theorem cell6_meet : iter 106 35667730 = iter 106 321009569 := by
  decide +kernel
/-- Cell 7 at j = 483: u = 35 + 483*256 = 123683, B = 71241490, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 71241490 = 1 ∧ iter 131 641173409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71241490 ↔ P 641173409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 45236. -/
theorem cell7_meet : iter 55 71241490 = iter 55 641173409 := by
  decide +kernel
/-- Cell 8 at j = 483: u = 419 + 483*512 = 247715, B = 142683922, arrivals 86/132. -/
theorem cell8_arrivals :
    iter 86 142683922 = 1 ∧ iter 132 1284155297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142683922 ↔ P 1284155297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 2. -/
theorem cell8_meet : iter 131 142683922 = iter 131 1284155297 := by
  decide +kernel
/-- Cell 9 at j = 483: u = 675 + 483*1024 = 495267, B = 285273874, arrivals 133/201. -/
theorem cell9_arrivals :
    iter 133 285273874 = 1 ∧ iter 201 2567464865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285273874 ↔ P 2567464865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 285273874 = iter 200 2567464865 := by
  decide +kernel
/-- Cell 10 at j = 483: u = 163 + 483*2048 = 989347, B = 569863954, arrivals 134/134. -/
theorem cell10_arrivals :
    iter 134 569863954 = 1 ∧ iter 134 5128775585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569863954 ↔ P 5128775585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 60, value 33923. -/
theorem cell10_meet : iter 60 569863954 = iter 60 5128775585 := by
  decide +kernel
/-- Cell 11 at j = 483: u = 1187 + 483*4096 = 1979555, B = 1140223762, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 1140223762 = 1 ∧ iter 119 10262013857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140223762 ↔ P 10262013857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 10739. -/
theorem cell11_meet : iter 69 1140223762 = iter 69 10262013857 := by
  decide +kernel
/-- Cell 12 at j = 483: u = 7331 + 483*8192 = 3964067, B = 2283302674, arrivals 174/174. -/
theorem cell12_arrivals :
    iter 174 2283302674 = 1 ∧ iter 174 20549724065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2283302674 ↔ P 20549724065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 45, value 2036486. -/
theorem cell12_meet : iter 45 2283302674 = iter 45 20549724065 := by
  decide +kernel
/-- Cell 13 at j = 483: u = 3235 + 483*16384 = 7916707, B = 4560023314, arrivals 175/175. -/
theorem cell13_arrivals :
    iter 175 4560023314 = 1 ∧ iter 175 41040209825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4560023314 ↔ P 41040209825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 36603902. -/
theorem cell13_meet : iter 45 4560023314 = iter 45 41040209825 := by
  decide +kernel
/-- Cell 14 at j = 483: u = 11427 + 483*32768 = 15838371, B = 9122901778, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 9122901778 = 1 ∧ iter 138 82106116001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9122901778 ↔ P 82106116001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 114, value 692. -/
theorem cell14_meet : iter 114 9122901778 = iter 114 82106116001 := by
  decide +kernel
/-- Cell 16 at j = 483: u = 27811 + 483*131072 = 63335587, B = 36481298194, arrivals 94/94. -/
theorem cell16_arrivals :
    iter 94 36481298194 = 1 ∧ iter 94 328331683745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36481298194 ↔ P 328331683745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 108336980. -/
theorem cell16_meet : iter 29 36481298194 = iter 29 328331683745 := by
  decide +kernel
/-- Cell 17 at j = 483: u = 224419 + 483*262144 = 126839971, B = 73059823378, arrivals 198/141. -/
theorem cell17_arrivals :
    iter 198 73059823378 = 1 ∧ iter 141 657538410401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73059823378 ↔ P 657538410401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 73059823378 ≠ iter k 657538410401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 483: u = 93347 + 483*524288 = 253324451, B = 145914883858, arrivals 153/142. -/
theorem cell18_arrivals :
    iter 153 145914883858 = 1 ∧ iter 142 1313233954721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145914883858 ↔ P 1313233954721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 145914883858 ≠ iter k 1313233954721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 483: u = 409824419 + 483*452984832 = 219201498275, B = 126260063006482, arrivals 242/261. -/
theorem cell28_arrivals :
    iter 242 126260063006482 = 1 ∧ iter 261 1136340567058337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126260063006482 ↔ P 1136340567058337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 126260063006482 ≠ iter k 1136340567058337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 483: [0, 2, 4, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 556498 ≠ iter k 5008481 ∧
    iter k 2229778 ≠ iter k 20068001 ∧
    iter k 8913682 ≠ iter k 80223137 ∧
    iter k 73059823378 ≠ iter k 657538410401 ∧
    iter k 145914883858 ≠ iter k 1313233954721 ∧
    iter k 126260063006482 ≠ iter k 1136340567058337 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ483
