set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 672.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 672, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 672 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 672.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ672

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










/-- Cell 0 at j = 672: u = 0 + 672*2 = 1344, B = 774226, arrivals 88/110. -/
theorem cell0_arrivals :
    iter 88 774226 = 1 ∧ iter 110 6968033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774226 ↔ P 6968033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 774226 = iter 109 6968033 := by
  decide +kernel
/-- Cell 1 at j = 672: u = 1 + 672*4 = 2689, B = 1548946, arrivals 70/62. -/
theorem cell1_arrivals :
    iter 70 1548946 = 1 ∧ iter 62 13940513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1548946 ↔ P 13940513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 2. -/
theorem cell1_meet : iter 69 1548946 = iter 69 13940513 := by
  decide +kernel
/-- Cell 2 at j = 672: u = 7 + 672*8 = 5383, B = 3100690, arrivals 109/193. -/
theorem cell2_arrivals :
    iter 109 3100690 = 1 ∧ iter 193 27906209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3100690 ↔ P 27906209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 3100690 = iter 192 27906209 := by
  decide +kernel
/-- Cell 3 at j = 672: u = 11 + 672*16 = 10763, B = 6199570, arrivals 148/129. -/
theorem cell3_arrivals :
    iter 148 6199570 = 1 ∧ iter 129 55796129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6199570 ↔ P 55796129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6199570 ≠ iter k 55796129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 672: u = 19 + 672*32 = 21523, B = 12397330, arrivals 187/111. -/
theorem cell4_arrivals :
    iter 187 12397330 = 1 ∧ iter 111 111575969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12397330 ↔ P 111575969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 12397330 = iter 186 111575969 := by
  decide +kernel
/-- Cell 5 at j = 672: u = 3 + 672*64 = 43011, B = 24774418, arrivals 93/93. -/
theorem cell5_arrivals :
    iter 93 24774418 = 1 ∧ iter 93 222969761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24774418 ↔ P 222969761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 9417161. -/
theorem cell5_meet : iter 22 24774418 = iter 22 222969761 := by
  decide +kernel
/-- Cell 6 at j = 672: u = 99 + 672*128 = 86115, B = 49602322, arrivals 67/170. -/
theorem cell6_arrivals :
    iter 67 49602322 = 1 ∧ iter 170 446420897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49602322 ↔ P 446420897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 49602322 ≠ iter k 446420897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 672: u = 35 + 672*256 = 172067, B = 99110674, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 99110674 = 1 ∧ iter 114 891996065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99110674 ↔ P 891996065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9922259. -/
theorem cell7_meet : iter 16 99110674 = iter 16 891996065 := by
  decide +kernel
/-- Cell 8 at j = 672: u = 419 + 672*512 = 344483, B = 198422290, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 198422290 = 1 ∧ iter 115 1785800609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198422290 ↔ P 1785800609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 14898476. -/
theorem cell8_meet : iter 18 198422290 = iter 18 1785800609 := by
  decide +kernel
/-- Cell 9 at j = 672: u = 675 + 672*1024 = 688803, B = 396750610, arrivals 81/81. -/
theorem cell9_arrivals :
    iter 81 396750610 = 1 ∧ iter 81 3570755489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396750610 ↔ P 3570755489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 6221. -/
theorem cell9_meet : iter 54 396750610 = iter 54 3570755489 := by
  decide +kernel
/-- Cell 10 at j = 672: u = 163 + 672*2048 = 1376419, B = 792817426, arrivals 79/182. -/
theorem cell10_arrivals :
    iter 79 792817426 = 1 ∧ iter 182 7135356833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792817426 ↔ P 7135356833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 792817426 ≠ iter k 7135356833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 672: u = 1187 + 672*4096 = 2753699, B = 1586130706, arrivals 118/156. -/
theorem cell11_arrivals :
    iter 118 1586130706 = 1 ∧ iter 156 14275176353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1586130706 ↔ P 14275176353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1586130706 = iter 155 14275176353 := by
  decide +kernel
/-- Cell 12 at j = 672: u = 7331 + 672*8192 = 5512355, B = 3175116562, arrivals 84/222. -/
theorem cell12_arrivals :
    iter 84 3175116562 = 1 ∧ iter 222 28576049057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3175116562 ↔ P 28576049057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 3175116562 = iter 221 28576049057 := by
  decide +kernel
/-- Cell 13 at j = 672: u = 3235 + 672*16384 = 11013283, B = 6343651090, arrivals 120/147. -/
theorem cell13_arrivals :
    iter 120 6343651090 = 1 ∧ iter 147 57092859809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6343651090 ↔ P 57092859809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6343651090 ≠ iter k 57092859809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 672: u = 11427 + 672*32768 = 22031523, B = 12690157330, arrivals 186/159. -/
theorem cell14_arrivals :
    iter 186 12690157330 = 1 ∧ iter 159 114211415969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12690157330 ↔ P 114211415969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12690157330 ≠ iter k 114211415969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 672: u = 27811 + 672*131072 = 88108195, B = 50750320402, arrivals 188/123. -/
theorem cell16_arrivals :
    iter 188 50750320402 = 1 ∧ iter 123 456752883617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50750320402 ↔ P 456752883617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 50750320402 ≠ iter k 456752883617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 672: u = 224419 + 672*262144 = 176385187, B = 101597867794, arrivals 151/227. -/
theorem cell17_arrivals :
    iter 151 101597867794 = 1 ∧ iter 227 914380810145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101597867794 ↔ P 914380810145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 101597867794 = iter 226 914380810145 := by
  decide +kernel
/-- Cell 18 at j = 672: u = 93347 + 672*524288 = 352414883, B = 202990972690, arrivals 155/155. -/
theorem cell18_arrivals :
    iter 155 202990972690 = 1 ∧ iter 155 1826918754209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202990972690 ↔ P 1826918754209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 362096669. -/
theorem cell18_meet : iter 44 202990972690 = iter 44 1826918754209 := by
  decide +kernel
/-- Cell 28 at j = 672: u = 409824419 + 672*452984832 = 304815631523, B = 175573803757330, arrivals 157/233. -/
theorem cell28_arrivals :
    iter 157 175573803757330 = 1 ∧ iter 233 1580164233815969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175573803757330 ↔ P 1580164233815969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 175573803757330 = iter 232 1580164233815969 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 672: [3, 6, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6199570 ≠ iter k 55796129 ∧
    iter k 49602322 ≠ iter k 446420897 ∧
    iter k 792817426 ≠ iter k 7135356833 ∧
    iter k 6343651090 ≠ iter k 57092859809 ∧
    iter k 12690157330 ≠ iter k 114211415969 ∧
    iter k 50750320402 ≠ iter k 456752883617 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ672
