set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1638.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1638, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1638 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1638.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1638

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










/-- Cell 0 at j = 1638: u = 0 + 1638*2 = 3276, B = 1887058, arrivals 140/102. -/
theorem cell0_arrivals :
    iter 140 1887058 = 1 ∧ iter 102 16983521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1887058 ↔ P 16983521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1887058 = iter 139 16983521 := by
  decide +kernel
/-- Cell 1 at j = 1638: u = 1 + 1638*4 = 6553, B = 3774610, arrivals 79/152. -/
theorem cell1_arrivals :
    iter 79 3774610 = 1 ∧ iter 152 33971489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3774610 ↔ P 33971489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3774610 ≠ iter k 33971489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1638: u = 7 + 1638*8 = 13111, B = 7552018, arrivals 77/107. -/
theorem cell2_arrivals :
    iter 77 7552018 = 1 ∧ iter 107 67968161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7552018 ↔ P 67968161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 7552018 = iter 106 67968161 := by
  decide +kernel
/-- Cell 3 at j = 1638: u = 11 + 1638*16 = 26219, B = 15102226, arrivals 143/78. -/
theorem cell3_arrivals :
    iter 143 15102226 = 1 ∧ iter 78 135920033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15102226 ↔ P 135920033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15102226 ≠ iter k 135920033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1638: u = 19 + 1638*32 = 52435, B = 30202642, arrivals 106/144. -/
theorem cell4_arrivals :
    iter 106 30202642 = 1 ∧ iter 144 271823777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30202642 ↔ P 271823777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 30202642 = iter 143 271823777 := by
  decide +kernel
/-- Cell 5 at j = 1638: u = 3 + 1638*64 = 104835, B = 60385042, arrivals 80/107. -/
theorem cell5_arrivals :
    iter 80 60385042 = 1 ∧ iter 107 543465377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60385042 ↔ P 543465377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60385042 ≠ iter k 543465377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1638: u = 99 + 1638*128 = 209763, B = 120823570, arrivals 184/222. -/
theorem cell6_arrivals :
    iter 184 120823570 = 1 ∧ iter 222 1087412129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120823570 ↔ P 1087412129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 221, value 2. -/
theorem cell6_meet : iter 221 120823570 = iter 221 1087412129 := by
  decide +kernel
/-- Cell 7 at j = 1638: u = 35 + 1638*256 = 419363, B = 241553170, arrivals 147/109. -/
theorem cell7_arrivals :
    iter 147 241553170 = 1 ∧ iter 109 2173978529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241553170 ↔ P 2173978529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 146, value 2. -/
theorem cell7_meet : iter 146 241553170 = iter 146 2173978529 := by
  decide +kernel
/-- Cell 8 at j = 1638: u = 419 + 1638*512 = 839075, B = 483307282, arrivals 83/167. -/
theorem cell8_arrivals :
    iter 83 483307282 = 1 ∧ iter 167 4349765537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483307282 ↔ P 4349765537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 166, value 2. -/
theorem cell8_meet : iter 166 483307282 = iter 166 4349765537 := by
  decide +kernel
/-- Cell 9 at j = 1638: u = 675 + 1638*1024 = 1677987, B = 966520594, arrivals 87/233. -/
theorem cell9_arrivals :
    iter 87 966520594 = 1 ∧ iter 233 8698685345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966520594 ↔ P 8698685345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 232, value 2. -/
theorem cell9_meet : iter 232 966520594 = iter 232 8698685345 := by
  decide +kernel
/-- Cell 10 at j = 1638: u = 163 + 1638*2048 = 3354787, B = 1932357394, arrivals 150/161. -/
theorem cell10_arrivals :
    iter 150 1932357394 = 1 ∧ iter 161 17391216545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1932357394 ↔ P 17391216545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1932357394 ≠ iter k 17391216545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1638: u = 1187 + 1638*4096 = 6710435, B = 3865210642, arrivals 208/208. -/
theorem cell11_arrivals :
    iter 208 3865210642 = 1 ∧ iter 208 34786895777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3865210642 ↔ P 34786895777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 116218334. -/
theorem cell11_meet : iter 32 3865210642 = iter 32 34786895777 := by
  decide +kernel
/-- Cell 12 at j = 1638: u = 7331 + 1638*8192 = 13425827, B = 7733276434, arrivals 236/236. -/
theorem cell12_arrivals :
    iter 236 7733276434 = 1 ∧ iter 236 69599487905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7733276434 ↔ P 69599487905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 460343. -/
theorem cell12_meet : iter 60 7733276434 = iter 60 69599487905 := by
  decide +kernel
/-- Cell 13 at j = 1638: u = 3235 + 1638*16384 = 26840227, B = 15459970834, arrivals 88/153. -/
theorem cell13_arrivals :
    iter 88 15459970834 = 1 ∧ iter 153 139139737505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15459970834 ↔ P 139139737505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15459970834 ≠ iter k 139139737505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1638: u = 11427 + 1638*32768 = 53685411, B = 30922796818, arrivals 276/165. -/
theorem cell14_arrivals :
    iter 276 30922796818 = 1 ∧ iter 165 278305171361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30922796818 ↔ P 278305171361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30922796818 ≠ iter k 278305171361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1638: u = 27811 + 1638*131072 = 214723747, B = 123680878354, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 123680878354 = 1 ∧ iter 186 1113127905185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123680878354 ↔ P 1113127905185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 882491132. -/
theorem cell16_meet : iter 42 123680878354 = iter 42 1113127905185 := by
  decide +kernel
/-- Cell 17 at j = 1638: u = 224419 + 1638*262144 = 429616291, B = 247458983698, arrivals 122/233. -/
theorem cell17_arrivals :
    iter 122 247458983698 = 1 ∧ iter 233 2227130853281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247458983698 ↔ P 2227130853281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 247458983698 ≠ iter k 2227130853281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1638: u = 93347 + 1638*524288 = 858877091, B = 494713204498, arrivals 188/158. -/
theorem cell18_arrivals :
    iter 188 494713204498 = 1 ∧ iter 158 4452418840481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494713204498 ↔ P 4452418840481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 494713204498 = iter 187 4452418840481 := by
  decide +kernel
/-- Cell 28 at j = 1638: u = 409824419 + 1638*452984832 = 742398979235, B = 427621812039442, arrivals 209/285. -/
theorem cell28_arrivals :
    iter 209 427621812039442 = 1 ∧ iter 285 3848596308354977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427621812039442 ↔ P 3848596308354977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 284, value 2. -/
theorem cell28_meet : iter 284 427621812039442 = iter 284 3848596308354977 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1638: [1, 3, 5, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3774610 ≠ iter k 33971489 ∧
    iter k 15102226 ≠ iter k 135920033 ∧
    iter k 60385042 ≠ iter k 543465377 ∧
    iter k 1932357394 ≠ iter k 17391216545 ∧
    iter k 15459970834 ≠ iter k 139139737505 ∧
    iter k 30922796818 ≠ iter k 278305171361 ∧
    iter k 247458983698 ≠ iter k 2227130853281 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1638
