set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3503.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3503, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3503 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3503.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3503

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










/-- Cell 0 at j = 3503: u = 0 + 3503*2 = 7006, B = 4035538, arrivals 95/122. -/
theorem cell0_arrivals :
    iter 95 4035538 = 1 ∧ iter 122 36319841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4035538 ↔ P 36319841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4035538 ≠ iter k 36319841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3503: u = 1 + 3503*4 = 14013, B = 8071570, arrivals 123/96. -/
theorem cell1_arrivals :
    iter 123 8071570 = 1 ∧ iter 96 72644129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8071570 ↔ P 72644129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8071570 ≠ iter k 72644129 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3503: u = 7 + 3503*8 = 28031, B = 16145938, arrivals 132/94. -/
theorem cell2_arrivals :
    iter 132 16145938 = 1 ∧ iter 94 145313441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16145938 ↔ P 145313441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16145938 = iter 131 145313441 := by
  decide +kernel
/-- Cell 3 at j = 3503: u = 11 + 3503*16 = 56059, B = 32290066, arrivals 171/125. -/
theorem cell3_arrivals :
    iter 171 32290066 = 1 ∧ iter 125 290610593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32290066 ↔ P 290610593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 32290066 = iter 170 290610593 := by
  decide +kernel
/-- Cell 4 at j = 3503: u = 19 + 3503*32 = 112115, B = 64578322, arrivals 88/69. -/
theorem cell4_arrivals :
    iter 88 64578322 = 1 ∧ iter 69 581204897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64578322 ↔ P 581204897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64578322 ≠ iter k 581204897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3503: u = 3 + 3503*64 = 224195, B = 129136402, arrivals 173/154. -/
theorem cell5_arrivals :
    iter 173 129136402 = 1 ∧ iter 154 1162227617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129136402 ↔ P 1162227617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129136402 ≠ iter k 1162227617 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3503: u = 99 + 3503*128 = 448483, B = 258326290, arrivals 98/212. -/
theorem cell6_arrivals :
    iter 98 258326290 = 1 ∧ iter 212 2324936609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258326290 ↔ P 2324936609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 258326290 = iter 211 2324936609 := by
  decide +kernel
/-- Cell 7 at j = 3503: u = 35 + 3503*256 = 896803, B = 516558610, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 516558610 = 1 ∧ iter 213 4649027489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516558610 ↔ P 4649027489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 116356925. -/
theorem cell7_meet : iter 18 516558610 = iter 18 4649027489 := by
  decide +kernel
/-- Cell 8 at j = 3503: u = 419 + 3503*512 = 1793955, B = 1033318162, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1033318162 = 1 ∧ iter 138 9299863457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033318162 ↔ P 9299863457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 4915307. -/
theorem cell8_meet : iter 41 1033318162 = iter 41 9299863457 := by
  decide +kernel
/-- Cell 9 at j = 3503: u = 675 + 3503*1024 = 3587747, B = 2066542354, arrivals 139/261. -/
theorem cell9_arrivals :
    iter 139 2066542354 = 1 ∧ iter 261 18598881185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2066542354 ↔ P 18598881185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 260, value 2. -/
theorem cell9_meet : iter 260 2066542354 = iter 260 18598881185 := by
  decide +kernel
/-- Cell 10 at j = 3503: u = 163 + 3503*2048 = 7174307, B = 4132400914, arrivals 132/102. -/
theorem cell10_arrivals :
    iter 132 4132400914 = 1 ∧ iter 102 37191608225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4132400914 ↔ P 37191608225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4132400914 = iter 131 37191608225 := by
  decide +kernel
/-- Cell 11 at j = 3503: u = 1187 + 3503*4096 = 14349475, B = 8265297682, arrivals 106/171. -/
theorem cell11_arrivals :
    iter 106 8265297682 = 1 ∧ iter 171 74387679137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8265297682 ↔ P 74387679137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8265297682 ≠ iter k 74387679137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3503: u = 7331 + 3503*8192 = 28703907, B = 16533450514, arrivals 180/142. -/
theorem cell12_arrivals :
    iter 180 16533450514 = 1 ∧ iter 142 148801054625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16533450514 ↔ P 148801054625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 16533450514 = iter 179 148801054625 := by
  decide +kernel
/-- Cell 13 at j = 3503: u = 3235 + 3503*16384 = 57396387, B = 33060318994, arrivals 105/135. -/
theorem cell13_arrivals :
    iter 105 33060318994 = 1 ∧ iter 135 297542870945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33060318994 ↔ P 297542870945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 33060318994 = iter 134 297542870945 := by
  decide +kernel
/-- Cell 14 at j = 3503: u = 11427 + 3503*32768 = 114797731, B = 66123493138, arrivals 174/182. -/
theorem cell14_arrivals :
    iter 174 66123493138 = 1 ∧ iter 182 595111438241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66123493138 ↔ P 595111438241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 66123493138 = iter 181 595111438241 := by
  decide +kernel
/-- Cell 16 at j = 3503: u = 27811 + 3503*131072 = 459173027, B = 264483663634, arrivals 268/268. -/
theorem cell16_arrivals :
    iter 268 264483663634 = 1 ∧ iter 268 2380352972705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264483663634 ↔ P 2380352972705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 279577919. -/
theorem cell16_meet : iter 40 264483663634 = iter 40 2380352972705 := by
  decide +kernel
/-- Cell 17 at j = 3503: u = 224419 + 3503*262144 = 918514851, B = 529064554258, arrivals 334/161. -/
theorem cell17_arrivals :
    iter 334 529064554258 = 1 ∧ iter 161 4761580988321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529064554258 ↔ P 4761580988321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 529064554258 ≠ iter k 4761580988321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3503: u = 93347 + 3503*524288 = 1836674211, B = 1057924345618, arrivals 110/270. -/
theorem cell18_arrivals :
    iter 110 1057924345618 = 1 ∧ iter 270 9521319110561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057924345618 ↔ P 9521319110561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1057924345618 = iter 269 9521319110561 := by
  decide +kernel
/-- Cell 28 at j = 3503: u = 409824419 + 3503*452984832 = 1587215690915, B = 914236237967122, arrivals 153/183. -/
theorem cell28_arrivals :
    iter 153 914236237967122 = 1 ∧ iter 183 8228126141704097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914236237967122 ↔ P 8228126141704097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 914236237967122 = iter 182 8228126141704097 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3503: [0, 1, 4, 5, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4035538 ≠ iter k 36319841 ∧
    iter k 8071570 ≠ iter k 72644129 ∧
    iter k 64578322 ≠ iter k 581204897 ∧
    iter k 129136402 ≠ iter k 1162227617 ∧
    iter k 8265297682 ≠ iter k 74387679137 ∧
    iter k 529064554258 ≠ iter k 4761580988321 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3503
