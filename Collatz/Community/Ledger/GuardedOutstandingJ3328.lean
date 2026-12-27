set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3328.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3328, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3328 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3328.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3328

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










/-- Cell 0 at j = 3328: u = 0 + 3328*2 = 6656, B = 3833938, arrivals 84/87. -/
theorem cell0_arrivals :
    iter 84 3833938 = 1 ∧ iter 87 34505441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3833938 ↔ P 34505441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3833938 ≠ iter k 34505441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3328: u = 1 + 3328*4 = 13313, B = 7668370, arrivals 161/207. -/
theorem cell1_arrivals :
    iter 161 7668370 = 1 ∧ iter 207 69015329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7668370 ↔ P 69015329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 206, value 2. -/
theorem cell1_meet : iter 206 7668370 = iter 206 69015329 := by
  decide +kernel
/-- Cell 2 at j = 3328: u = 7 + 3328*8 = 26631, B = 15339538, arrivals 78/208. -/
theorem cell2_arrivals :
    iter 78 15339538 = 1 ∧ iter 208 138055841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15339538 ↔ P 138055841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 15339538 = iter 207 138055841 := by
  decide +kernel
/-- Cell 3 at j = 3328: u = 11 + 3328*16 = 53259, B = 30677266, arrivals 163/125. -/
theorem cell3_arrivals :
    iter 163 30677266 = 1 ∧ iter 125 276095393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30677266 ↔ P 276095393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 30677266 = iter 162 276095393 := by
  decide +kernel
/-- Cell 4 at j = 3328: u = 19 + 3328*32 = 106515, B = 61352722, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 61352722 = 1 ∧ iter 145 552174497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61352722 ↔ P 552174497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 290. -/
theorem cell4_meet : iter 70 61352722 = iter 70 552174497 := by
  decide +kernel
/-- Cell 5 at j = 3328: u = 3 + 3328*64 = 212995, B = 122685202, arrivals 146/127. -/
theorem cell5_arrivals :
    iter 146 122685202 = 1 ∧ iter 127 1104166817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122685202 ↔ P 1104166817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122685202 ≠ iter k 1104166817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3328: u = 99 + 3328*128 = 426083, B = 245423890, arrivals 223/223. -/
theorem cell6_arrivals :
    iter 223 245423890 = 1 ∧ iter 223 2208815009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245423890 ↔ P 2208815009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 1707896. -/
theorem cell6_meet : iter 88 245423890 = iter 88 2208815009 := by
  decide +kernel
/-- Cell 7 at j = 3328: u = 35 + 3328*256 = 852003, B = 490753810, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 490753810 = 1 ∧ iter 94 4416784289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490753810 ↔ P 4416784289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49130795. -/
theorem cell7_meet : iter 16 490753810 = iter 16 4416784289 := by
  decide +kernel
/-- Cell 8 at j = 3328: u = 419 + 3328*512 = 1704355, B = 981708562, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 981708562 = 1 ∧ iter 149 8835377057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981708562 ↔ P 8835377057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 73711280. -/
theorem cell8_meet : iter 18 981708562 = iter 18 8835377057 := by
  decide +kernel
/-- Cell 9 at j = 3328: u = 675 + 3328*1024 = 3408547, B = 1963323154, arrivals 150/169. -/
theorem cell9_arrivals :
    iter 150 1963323154 = 1 ∧ iter 169 17669908385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1963323154 ↔ P 17669908385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1963323154 ≠ iter k 17669908385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3328: u = 163 + 3328*2048 = 6815907, B = 3925962514, arrivals 94/208. -/
theorem cell10_arrivals :
    iter 94 3925962514 = 1 ∧ iter 208 35333662625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3925962514 ↔ P 35333662625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3925962514 = iter 207 35333662625 := by
  decide +kernel
/-- Cell 11 at j = 3328: u = 1187 + 3328*4096 = 13632675, B = 7852420882, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 7852420882 = 1 ∧ iter 209 70671787937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7852420882 ↔ P 70671787937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 89, value 12494. -/
theorem cell11_meet : iter 89 7852420882 = iter 89 70671787937 := by
  decide +kernel
/-- Cell 12 at j = 3328: u = 7331 + 3328*8192 = 27270307, B = 15707696914, arrivals 172/148. -/
theorem cell12_arrivals :
    iter 172 15707696914 = 1 ∧ iter 148 141369272225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15707696914 ↔ P 141369272225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15707696914 = iter 171 141369272225 := by
  decide +kernel
/-- Cell 13 at j = 3328: u = 3235 + 3328*16384 = 54529187, B = 31408811794, arrivals 219/276. -/
theorem cell13_arrivals :
    iter 219 31408811794 = 1 ∧ iter 276 282679306145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31408811794 ↔ P 282679306145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31408811794 ≠ iter k 282679306145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3328: u = 11427 + 3328*32768 = 109063331, B = 62820478738, arrivals 136/155. -/
theorem cell14_arrivals :
    iter 136 62820478738 = 1 ∧ iter 155 565384308641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62820478738 ↔ P 565384308641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62820478738 ≠ iter k 565384308641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3328: u = 27811 + 3328*131072 = 436235427, B = 251271606034, arrivals 157/241. -/
theorem cell16_arrivals :
    iter 157 251271606034 = 1 ∧ iter 241 2261444454305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251271606034 ↔ P 2261444454305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 251271606034 = iter 240 2261444454305 := by
  decide +kernel
/-- Cell 17 at j = 3328: u = 224419 + 3328*262144 = 872639651, B = 502640439058, arrivals 177/153. -/
theorem cell17_arrivals :
    iter 177 502640439058 = 1 ∧ iter 153 4523763951521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502640439058 ↔ P 4523763951521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 502640439058 = iter 176 4523763951521 := by
  decide +kernel
/-- Cell 18 at j = 3328: u = 93347 + 3328*524288 = 1744923811, B = 1005076115218, arrivals 254/140. -/
theorem cell18_arrivals :
    iter 254 1005076115218 = 1 ∧ iter 140 9045685036961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005076115218 ↔ P 9045685036961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 1005076115218 = iter 253 9045685036961 := by
  decide +kernel
/-- Cell 28 at j = 3328: u = 409824419 + 3328*452984832 = 1507943345315, B = 868575366901522, arrivals 191/194. -/
theorem cell28_arrivals :
    iter 191 868575366901522 = 1 ∧ iter 194 7817178302113697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868575366901522 ↔ P 7817178302113697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 868575366901522 ≠ iter k 7817178302113697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3328: [0, 5, 9, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3833938 ≠ iter k 34505441 ∧
    iter k 122685202 ≠ iter k 1104166817 ∧
    iter k 1963323154 ≠ iter k 17669908385 ∧
    iter k 31408811794 ≠ iter k 282679306145 ∧
    iter k 62820478738 ≠ iter k 565384308641 ∧
    iter k 868575366901522 ≠ iter k 7817178302113697 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3328
