set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1465.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1465, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1465 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1465.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1465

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










/-- Cell 0 at j = 1465: u = 0 + 1465*2 = 2930, B = 1687762, arrivals 89/89. -/
theorem cell0_arrivals :
    iter 89 1687762 = 1 ∧ iter 89 15189857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1687762 ↔ P 15189857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 425. -/
theorem cell0_meet : iter 50 1687762 = iter 50 15189857 := by
  decide +kernel
/-- Cell 1 at j = 1465: u = 1 + 1465*4 = 5861, B = 3376018, arrivals 136/79. -/
theorem cell1_arrivals :
    iter 136 3376018 = 1 ∧ iter 79 30384161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3376018 ↔ P 30384161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3376018 ≠ iter k 30384161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1465: u = 7 + 1465*8 = 11727, B = 6754834, arrivals 91/164. -/
theorem cell2_arrivals :
    iter 91 6754834 = 1 ∧ iter 164 60793505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6754834 ↔ P 60793505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6754834 ≠ iter k 60793505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1465: u = 11 + 1465*16 = 23451, B = 13507858, arrivals 203/65. -/
theorem cell3_arrivals :
    iter 203 13507858 = 1 ∧ iter 65 121570721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13507858 ↔ P 121570721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 202, value 2. -/
theorem cell3_meet : iter 202 13507858 = iter 202 121570721 := by
  decide +kernel
/-- Cell 4 at j = 1465: u = 19 + 1465*32 = 46899, B = 27013906, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 27013906 = 1 ∧ iter 77 243125153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27013906 ↔ P 243125153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 913781. -/
theorem cell4_meet : iter 35 27013906 = iter 35 243125153 := by
  decide +kernel
/-- Cell 5 at j = 1465: u = 3 + 1465*64 = 93763, B = 54007570, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 54007570 = 1 ∧ iter 167 486068129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54007570 ↔ P 486068129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 1145. -/
theorem cell5_meet : iter 71 54007570 = iter 71 486068129 := by
  decide +kernel
/-- Cell 6 at j = 1465: u = 99 + 1465*128 = 187619, B = 108068626, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 108068626 = 1 ∧ iter 168 972617633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108068626 ↔ P 972617633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 12171449. -/
theorem cell6_meet : iter 19 108068626 = iter 19 972617633 := by
  decide +kernel
/-- Cell 7 at j = 1465: u = 35 + 1465*256 = 375075, B = 216043282, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 216043282 = 1 ∧ iter 85 1944389537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216043282 ↔ P 1944389537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 32443085. -/
theorem cell7_meet : iter 17 216043282 = iter 17 1944389537 := by
  decide +kernel
/-- Cell 8 at j = 1465: u = 419 + 1465*512 = 750499, B = 432287506, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 432287506 = 1 ∧ iter 135 3890587553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432287506 ↔ P 3890587553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 76, value 208676. -/
theorem cell8_meet : iter 76 432287506 = iter 76 3890587553 := by
  decide +kernel
/-- Cell 9 at j = 1465: u = 675 + 1465*1024 = 1500835, B = 864481042, arrivals 82/136. -/
theorem cell9_arrivals :
    iter 82 864481042 = 1 ∧ iter 136 7780329377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864481042 ↔ P 7780329377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 864481042 = iter 135 7780329377 := by
  decide +kernel
/-- Cell 10 at j = 1465: u = 163 + 1465*2048 = 3000483, B = 1728278290, arrivals 153/153. -/
theorem cell10_arrivals :
    iter 153 1728278290 = 1 ∧ iter 153 15554504609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1728278290 ↔ P 15554504609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 83522. -/
theorem cell10_meet : iter 92 1728278290 = iter 92 15554504609 := by
  decide +kernel
/-- Cell 11 at j = 1465: u = 1187 + 1465*4096 = 6001827, B = 3457052434, arrivals 119/165. -/
theorem cell11_arrivals :
    iter 119 3457052434 = 1 ∧ iter 165 31113471905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3457052434 ↔ P 31113471905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 3457052434 = iter 164 31113471905 := by
  decide +kernel
/-- Cell 12 at j = 1465: u = 7331 + 1465*8192 = 12008611, B = 6916960018, arrivals 117/169. -/
theorem cell12_arrivals :
    iter 117 6916960018 = 1 ∧ iter 169 62252640161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6916960018 ↔ P 62252640161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 6916960018 = iter 168 62252640161 := by
  decide +kernel
/-- Cell 13 at j = 1465: u = 3235 + 1465*16384 = 24005795, B = 13827338002, arrivals 175/170. -/
theorem cell13_arrivals :
    iter 175 13827338002 = 1 ∧ iter 170 124446042017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13827338002 ↔ P 124446042017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13827338002 ≠ iter k 124446042017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1465: u = 11427 + 1465*32768 = 48016547, B = 27657531154, arrivals 214/149. -/
theorem cell14_arrivals :
    iter 214 27657531154 = 1 ∧ iter 149 248917780385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27657531154 ↔ P 248917780385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27657531154 ≠ iter k 248917780385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1465: u = 27811 + 1465*131072 = 192048291, B = 110619815698, arrivals 124/178. -/
theorem cell16_arrivals :
    iter 124 110619815698 = 1 ∧ iter 178 995578341281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110619815698 ↔ P 995578341281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 177, value 2. -/
theorem cell16_meet : iter 177 110619815698 = iter 177 995578341281 := by
  decide +kernel
/-- Cell 17 at j = 1465: u = 224419 + 1465*262144 = 384265379, B = 221336858386, arrivals 206/144. -/
theorem cell17_arrivals :
    iter 206 221336858386 = 1 ∧ iter 144 1992031725473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221336858386 ↔ P 1992031725473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 221336858386 = iter 205 1992031725473 := by
  decide +kernel
/-- Cell 18 at j = 1465: u = 93347 + 1465*524288 = 768175267, B = 442468953874, arrivals 180/172. -/
theorem cell18_arrivals :
    iter 180 442468953874 = 1 ∧ iter 172 3982220584865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442468953874 ↔ P 3982220584865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 442468953874 = iter 179 3982220584865 := by
  decide +kernel
/-- Cell 28 at j = 1465: u = 409824419 + 1465*452984832 = 664032603299, B = 382482779500306, arrivals 150/269. -/
theorem cell28_arrivals :
    iter 150 382482779500306 = 1 ∧ iter 269 3442345015502753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382482779500306 ↔ P 3442345015502753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 382482779500306 ≠ iter k 3442345015502753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1465: [1, 2, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3376018 ≠ iter k 30384161 ∧
    iter k 6754834 ≠ iter k 60793505 ∧
    iter k 13827338002 ≠ iter k 124446042017 ∧
    iter k 27657531154 ≠ iter k 248917780385 ∧
    iter k 382482779500306 ≠ iter k 3442345015502753 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1465
