set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 39.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 39, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 39 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 39.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ39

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










/-- Cell 0 at j = 39: u = 0 + 39*2 = 78, B = 45010, arrivals 60/60. -/
theorem cell0_arrivals :
    iter 60 45010 = 1 ∧ iter 60 405089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45010 ↔ P 405089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 14438. -/
theorem cell0_meet : iter 27 45010 = iter 27 405089 := by
  decide +kernel
/-- Cell 1 at j = 39: u = 1 + 39*4 = 157, B = 90514, arrivals 77/134. -/
theorem cell1_arrivals :
    iter 77 90514 = 1 ∧ iter 134 814625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90514 ↔ P 814625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 90514 ≠ iter k 814625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 39: u = 7 + 39*8 = 319, B = 183826, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 183826 = 1 ∧ iter 97 1654433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183826 ↔ P 1654433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 38. -/
theorem cell2_meet : iter 82 183826 = iter 82 1654433 := by
  decide +kernel
/-- Cell 3 at j = 39: u = 11 + 39*16 = 635, B = 365842, arrivals 63/79. -/
theorem cell3_arrivals :
    iter 63 365842 = 1 ∧ iter 79 3292577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365842 ↔ P 3292577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 2. -/
theorem cell3_meet : iter 78 365842 = iter 78 3292577 := by
  decide +kernel
/-- Cell 4 at j = 39: u = 19 + 39*32 = 1267, B = 729874, arrivals 72/113. -/
theorem cell4_arrivals :
    iter 72 729874 = 1 ∧ iter 113 6568865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729874 ↔ P 6568865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 729874 ≠ iter k 6568865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 39: u = 3 + 39*64 = 2499, B = 1439506, arrivals 130/157. -/
theorem cell5_arrivals :
    iter 130 1439506 = 1 ∧ iter 157 12955553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1439506 ↔ P 12955553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 1439506 ≠ iter k 12955553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 39: u = 99 + 39*128 = 5091, B = 2932498, arrivals 158/120. -/
theorem cell6_arrivals :
    iter 158 2932498 = 1 ∧ iter 120 26392481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2932498 ↔ P 26392481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 2932498 = iter 157 26392481 := by
  decide +kernel
/-- Cell 7 at j = 39: u = 35 + 39*256 = 10019, B = 5771026, arrivals 83/102. -/
theorem cell7_arrivals :
    iter 83 5771026 = 1 ∧ iter 102 51939233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5771026 ↔ P 51939233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 5771026 ≠ iter k 51939233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 39: u = 419 + 39*512 = 20387, B = 11742994, arrivals 122/225. -/
theorem cell8_arrivals :
    iter 122 11742994 = 1 ∧ iter 225 105686945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11742994 ↔ P 105686945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 11742994 ≠ iter k 105686945 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 39: u = 675 + 39*1024 = 40611, B = 23392018, arrivals 104/69. -/
theorem cell9_arrivals :
    iter 104 23392018 = 1 ∧ iter 69 210528161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23392018 ↔ P 210528161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 23392018 ≠ iter k 210528161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 39: u = 163 + 39*2048 = 80035, B = 46100242, arrivals 86/154. -/
theorem cell10_arrivals :
    iter 86 46100242 = 1 ∧ iter 154 414902177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46100242 ↔ P 414902177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 46100242 = iter 153 414902177 := by
  decide +kernel
/-- Cell 11 at j = 39: u = 1187 + 39*4096 = 160931, B = 92696338, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 92696338 = 1 ∧ iter 136 834267041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92696338 ↔ P 834267041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 619373. -/
theorem cell11_meet : iter 31 92696338 = iter 31 834267041 := by
  decide +kernel
/-- Cell 12 at j = 39: u = 7331 + 39*8192 = 326819, B = 188247826, arrivals 126/183. -/
theorem cell12_arrivals :
    iter 126 188247826 = 1 ∧ iter 183 1694230433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188247826 ↔ P 1694230433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 188247826 ≠ iter k 1694230433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 39: u = 3235 + 39*16384 = 642211, B = 369913618, arrivals 108/154. -/
theorem cell13_arrivals :
    iter 108 369913618 = 1 ∧ iter 154 3329222561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369913618 ↔ P 3329222561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 369913618 = iter 153 3329222561 := by
  decide +kernel
/-- Cell 14 at j = 39: u = 11427 + 39*32768 = 1289379, B = 742682386, arrivals 93/185. -/
theorem cell14_arrivals :
    iter 93 742682386 = 1 ∧ iter 185 6684141473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742682386 ↔ P 6684141473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 742682386 = iter 184 6684141473 := by
  decide +kernel
/-- Cell 16 at j = 39: u = 27811 + 39*131072 = 5139619, B = 2960420626, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 2960420626 = 1 ∧ iter 114 26643785633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2960420626 ↔ P 26643785633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 4395719. -/
theorem cell16_meet : iter 30 2960420626 = iter 30 26643785633 := by
  decide +kernel
/-- Cell 17 at j = 39: u = 224419 + 39*262144 = 10448035, B = 6018068242, arrivals 131/234. -/
theorem cell17_arrivals :
    iter 131 6018068242 = 1 ∧ iter 234 54162614177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6018068242 ↔ P 54162614177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 6018068242 ≠ iter k 54162614177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 39: u = 93347 + 39*524288 = 20540579, B = 11831373586, arrivals 94/116. -/
theorem cell18_arrivals :
    iter 94 11831373586 = 1 ∧ iter 116 106482362273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11831373586 ↔ P 106482362273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 115, value 2. -/
theorem cell18_meet : iter 115 11831373586 = iter 115 106482362273 := by
  decide +kernel
/-- Cell 28 at j = 39: u = 409824419 + 39*452984832 = 18076232867, B = 10411910131474, arrivals 213/121. -/
theorem cell28_arrivals :
    iter 213 10411910131474 = 1 ∧ iter 121 93707191183265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10411910131474 ↔ P 93707191183265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 10411910131474 = iter 212 93707191183265 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 39: [1, 4, 5, 7, 8, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 90514 ≠ iter k 814625 ∧
    iter k 729874 ≠ iter k 6568865 ∧
    iter k 1439506 ≠ iter k 12955553 ∧
    iter k 5771026 ≠ iter k 51939233 ∧
    iter k 11742994 ≠ iter k 105686945 ∧
    iter k 23392018 ≠ iter k 210528161 ∧
    iter k 188247826 ≠ iter k 1694230433 ∧
    iter k 6018068242 ≠ iter k 54162614177 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ39
