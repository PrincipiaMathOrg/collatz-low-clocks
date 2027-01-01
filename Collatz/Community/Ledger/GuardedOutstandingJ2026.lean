set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2026.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2026, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2026 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2026.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2026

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










/-- Cell 0 at j = 2026: u = 0 + 2026*2 = 4052, B = 2334034, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 2334034 = 1 ∧ iter 118 21006305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2334034 ↔ P 21006305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 20. -/
theorem cell0_meet : iter 112 2334034 = iter 112 21006305 := by
  decide +kernel
/-- Cell 1 at j = 2026: u = 1 + 2026*4 = 8105, B = 4668562, arrivals 165/127. -/
theorem cell1_arrivals :
    iter 165 4668562 = 1 ∧ iter 127 42017057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4668562 ↔ P 42017057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4668562 = iter 164 42017057 := by
  decide +kernel
/-- Cell 2 at j = 2026: u = 7 + 2026*8 = 16215, B = 9339922, arrivals 128/174. -/
theorem cell2_arrivals :
    iter 128 9339922 = 1 ∧ iter 174 84059297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9339922 ↔ P 84059297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 173, value 2. -/
theorem cell2_meet : iter 173 9339922 = iter 173 84059297 := by
  decide +kernel
/-- Cell 3 at j = 2026: u = 11 + 2026*16 = 32427, B = 18678034, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 18678034 = 1 ∧ iter 129 168102305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18678034 ↔ P 168102305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 221870. -/
theorem cell3_meet : iter 27 18678034 = iter 27 168102305 := by
  decide +kernel
/-- Cell 4 at j = 2026: u = 19 + 2026*32 = 64851, B = 37354258, arrivals 57/111. -/
theorem cell4_arrivals :
    iter 57 37354258 = 1 ∧ iter 111 336188321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37354258 ↔ P 336188321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 37354258 = iter 110 336188321 := by
  decide +kernel
/-- Cell 5 at j = 2026: u = 3 + 2026*64 = 129667, B = 74688274, arrivals 131/93. -/
theorem cell5_arrivals :
    iter 131 74688274 = 1 ∧ iter 93 672194465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74688274 ↔ P 672194465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 74688274 = iter 130 672194465 := by
  decide +kernel
/-- Cell 6 at j = 2026: u = 99 + 2026*128 = 259427, B = 149430034, arrivals 108/108. -/
theorem cell6_arrivals :
    iter 108 149430034 = 1 ∧ iter 108 1344870305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149430034 ↔ P 1344870305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 3993806. -/
theorem cell6_meet : iter 29 149430034 = iter 29 1344870305 := by
  decide +kernel
/-- Cell 7 at j = 2026: u = 35 + 2026*256 = 518691, B = 298766098, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 298766098 = 1 ∧ iter 141 2688894881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298766098 ↔ P 2688894881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 41, value 473726. -/
theorem cell7_meet : iter 41 298766098 = iter 41 2688894881 := by
  decide +kernel
/-- Cell 8 at j = 2026: u = 419 + 2026*512 = 1037731, B = 597733138, arrivals 183/183. -/
theorem cell8_arrivals :
    iter 183 597733138 = 1 ∧ iter 183 5379598241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597733138 ↔ P 5379598241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 151472045. -/
theorem cell8_meet : iter 21 597733138 = iter 21 5379598241 := by
  decide +kernel
/-- Cell 9 at j = 2026: u = 675 + 2026*1024 = 2075299, B = 1195372306, arrivals 181/127. -/
theorem cell9_arrivals :
    iter 181 1195372306 = 1 ∧ iter 127 10758350753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195372306 ↔ P 10758350753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1195372306 = iter 180 10758350753 := by
  decide +kernel
/-- Cell 10 at j = 2026: u = 163 + 2026*2048 = 4149411, B = 2390060818, arrivals 212/201. -/
theorem cell10_arrivals :
    iter 212 2390060818 = 1 ∧ iter 201 21510547361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2390060818 ↔ P 21510547361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2390060818 ≠ iter k 21510547361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2026: u = 1187 + 2026*4096 = 8299683, B = 4780617490, arrivals 145/213. -/
theorem cell11_arrivals :
    iter 145 4780617490 = 1 ∧ iter 213 43025557409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4780617490 ↔ P 43025557409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 212, value 2. -/
theorem cell11_meet : iter 212 4780617490 = iter 212 43025557409 := by
  decide +kernel
/-- Cell 12 at j = 2026: u = 7331 + 2026*8192 = 16604323, B = 9564090130, arrivals 114/114. -/
theorem cell12_arrivals :
    iter 114 9564090130 = 1 ∧ iter 114 86076811169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9564090130 ↔ P 86076811169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 3415952. -/
theorem cell12_meet : iter 59 9564090130 = iter 59 86076811169 := by
  decide +kernel
/-- Cell 13 at j = 2026: u = 3235 + 2026*16384 = 33197219, B = 19121598226, arrivals 101/115. -/
theorem cell13_arrivals :
    iter 101 19121598226 = 1 ∧ iter 115 172094384033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19121598226 ↔ P 172094384033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 114, value 2. -/
theorem cell13_meet : iter 114 19121598226 = iter 114 172094384033 := by
  decide +kernel
/-- Cell 14 at j = 2026: u = 11427 + 2026*32768 = 66399395, B = 38246051602, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 38246051602 = 1 ∧ iter 148 344214464417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38246051602 ↔ P 344214464417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 192314. -/
theorem cell14_meet : iter 81 38246051602 = iter 81 344214464417 := by
  decide +kernel
/-- Cell 16 at j = 2026: u = 27811 + 2026*131072 = 265579683, B = 152973897490, arrivals 142/134. -/
theorem cell16_arrivals :
    iter 142 152973897490 = 1 ∧ iter 134 1376765077409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152973897490 ↔ P 1376765077409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 152973897490 = iter 141 1376765077409 := by
  decide +kernel
/-- Cell 17 at j = 2026: u = 224419 + 2026*262144 = 531328163, B = 306045021970, arrivals 119/170. -/
theorem cell17_arrivals :
    iter 119 306045021970 = 1 ∧ iter 170 2754405197729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306045021970 ↔ P 2754405197729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 306045021970 ≠ iter k 2754405197729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2026: u = 93347 + 2026*524288 = 1062300835, B = 611885281042, arrivals 220/204. -/
theorem cell18_arrivals :
    iter 220 611885281042 = 1 ∧ iter 204 5506967529377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611885281042 ↔ P 5506967529377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 611885281042 = iter 219 5506967529377 := by
  decide +kernel
/-- Cell 28 at j = 2026: u = 409824419 + 2026*452984832 = 918157094051, B = 528858486173458, arrivals 176/198. -/
theorem cell28_arrivals :
    iter 176 528858486173458 = 1 ∧ iter 198 4759726375561121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528858486173458 ↔ P 4759726375561121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 528858486173458 = iter 197 4759726375561121 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2026: [10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2390060818 ≠ iter k 21510547361 ∧
    iter k 306045021970 ≠ iter k 2754405197729 :=
  ⟨cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2026
