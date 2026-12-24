set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2446.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2446, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2446 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2446.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2446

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










/-- Cell 0 at j = 2446: u = 0 + 2446*2 = 4892, B = 2817874, arrivals 131/58. -/
theorem cell0_arrivals :
    iter 131 2817874 = 1 ∧ iter 58 25360865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2817874 ↔ P 25360865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2817874 ≠ iter k 25360865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2446: u = 1 + 2446*4 = 9785, B = 5636242, arrivals 89/59. -/
theorem cell1_arrivals :
    iter 89 5636242 = 1 ∧ iter 59 50726177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5636242 ↔ P 50726177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 5636242 = iter 88 50726177 := by
  decide +kernel
/-- Cell 2 at j = 2446: u = 7 + 2446*8 = 19575, B = 11275282, arrivals 103/122. -/
theorem cell2_arrivals :
    iter 103 11275282 = 1 ∧ iter 122 101477537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11275282 ↔ P 101477537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11275282 ≠ iter k 101477537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2446: u = 11 + 2446*16 = 39147, B = 22548754, arrivals 91/161. -/
theorem cell3_arrivals :
    iter 91 22548754 = 1 ∧ iter 161 202938785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22548754 ↔ P 202938785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 22548754 = iter 160 202938785 := by
  decide +kernel
/-- Cell 4 at j = 2446: u = 19 + 2446*32 = 78291, B = 45095698, arrivals 124/116. -/
theorem cell4_arrivals :
    iter 124 45095698 = 1 ∧ iter 116 405861281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45095698 ↔ P 405861281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 45095698 = iter 123 405861281 := by
  decide +kernel
/-- Cell 5 at j = 2446: u = 3 + 2446*64 = 156547, B = 90171154, arrivals 117/182. -/
theorem cell5_arrivals :
    iter 117 90171154 = 1 ∧ iter 182 811540385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90171154 ↔ P 811540385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90171154 ≠ iter k 811540385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2446: u = 99 + 2446*128 = 313187, B = 180395794, arrivals 126/267. -/
theorem cell6_arrivals :
    iter 126 180395794 = 1 ∧ iter 267 1623562145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180395794 ↔ P 1623562145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 180395794 ≠ iter k 1623562145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2446: u = 35 + 2446*256 = 626211, B = 360697618, arrivals 138/127. -/
theorem cell7_arrivals :
    iter 138 360697618 = 1 ∧ iter 127 3246278561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360697618 ↔ P 3246278561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 360697618 ≠ iter k 3246278561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2446: u = 419 + 2446*512 = 1252771, B = 721596178, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 721596178 = 1 ∧ iter 166 6494365601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721596178 ↔ P 6494365601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 81271235. -/
theorem cell8_meet : iter 19 721596178 = iter 19 6494365601 := by
  decide +kernel
/-- Cell 9 at j = 2446: u = 675 + 2446*1024 = 2505379, B = 1443098386, arrivals 205/113. -/
theorem cell9_arrivals :
    iter 205 1443098386 = 1 ∧ iter 113 12987885473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1443098386 ↔ P 12987885473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 1443098386 = iter 204 12987885473 := by
  decide +kernel
/-- Cell 10 at j = 2446: u = 163 + 2446*2048 = 5009571, B = 2885512978, arrivals 130/179. -/
theorem cell10_arrivals :
    iter 130 2885512978 = 1 ∧ iter 179 25969616801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2885512978 ↔ P 25969616801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2885512978 ≠ iter k 25969616801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2446: u = 1187 + 2446*4096 = 10020003, B = 5771521810, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 5771521810 = 1 ∧ iter 180 51943696289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5771521810 ↔ P 51943696289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 12854585. -/
theorem cell11_meet : iter 31 5771521810 = iter 31 51943696289 := by
  decide +kernel
/-- Cell 12 at j = 2446: u = 7331 + 2446*8192 = 20044963, B = 11545898770, arrivals 113/132. -/
theorem cell12_arrivals :
    iter 113 11545898770 = 1 ∧ iter 132 103913088929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11545898770 ↔ P 103913088929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11545898770 ≠ iter k 103913088929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2446: u = 3235 + 2446*16384 = 40078499, B = 23085215506, arrivals 171/125. -/
theorem cell13_arrivals :
    iter 171 23085215506 = 1 ∧ iter 125 207766939553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23085215506 ↔ P 207766939553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 23085215506 = iter 170 207766939553 := by
  decide +kernel
/-- Cell 14 at j = 2446: u = 11427 + 2446*32768 = 80161955, B = 46173286162, arrivals 118/183. -/
theorem cell14_arrivals :
    iter 118 46173286162 = 1 ∧ iter 183 415559575457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46173286162 ↔ P 415559575457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46173286162 ≠ iter k 415559575457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2446: u = 27811 + 2446*131072 = 320629923, B = 184682835730, arrivals 136/174. -/
theorem cell16_arrivals :
    iter 136 184682835730 = 1 ∧ iter 174 1662145521569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184682835730 ↔ P 1662145521569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 184682835730 = iter 173 1662145521569 := by
  decide +kernel
/-- Cell 17 at j = 2446: u = 224419 + 2446*262144 = 641428643, B = 369462898450, arrivals 118/324. -/
theorem cell17_arrivals :
    iter 118 369462898450 = 1 ∧ iter 324 3325166086049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369462898450 ↔ P 3325166086049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 323, value 2. -/
theorem cell17_meet : iter 323 369462898450 = iter 323 3325166086049 := by
  decide +kernel
/-- Cell 18 at j = 2446: u = 93347 + 2446*524288 = 1282501795, B = 738721034002, arrivals 176/130. -/
theorem cell18_arrivals :
    iter 176 738721034002 = 1 ∧ iter 130 6648489306017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738721034002 ↔ P 6648489306017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 738721034002 = iter 175 6648489306017 := by
  decide +kernel
/-- Cell 28 at j = 2446: u = 409824419 + 2446*452984832 = 1108410723491, B = 638444576730898, arrivals 227/211. -/
theorem cell28_arrivals :
    iter 227 638444576730898 = 1 ∧ iter 211 5746001190578081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638444576730898 ↔ P 5746001190578081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 638444576730898 = iter 226 5746001190578081 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2446: [0, 2, 5, 6, 7, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2817874 ≠ iter k 25360865 ∧
    iter k 11275282 ≠ iter k 101477537 ∧
    iter k 90171154 ≠ iter k 811540385 ∧
    iter k 180395794 ≠ iter k 1623562145 ∧
    iter k 360697618 ≠ iter k 3246278561 ∧
    iter k 2885512978 ≠ iter k 25969616801 ∧
    iter k 11545898770 ≠ iter k 103913088929 ∧
    iter k 46173286162 ≠ iter k 415559575457 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2446
