set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3744.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3744, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3744 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3744.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3744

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










/-- Cell 0 at j = 3744: u = 0 + 3744*2 = 7488, B = 4313170, arrivals 111/133. -/
theorem cell0_arrivals :
    iter 111 4313170 = 1 ∧ iter 133 38818529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4313170 ↔ P 38818529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 4313170 = iter 132 38818529 := by
  decide +kernel
/-- Cell 1 at j = 3744: u = 1 + 3744*4 = 14977, B = 8626834, arrivals 139/120. -/
theorem cell1_arrivals :
    iter 139 8626834 = 1 ∧ iter 120 77641505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8626834 ↔ P 77641505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8626834 ≠ iter k 77641505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3744: u = 7 + 3744*8 = 29959, B = 17256466, arrivals 235/140. -/
theorem cell2_arrivals :
    iter 235 17256466 = 1 ∧ iter 140 155308193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17256466 ↔ P 155308193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17256466 ≠ iter k 155308193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3744: u = 11 + 3744*16 = 59915, B = 34511122, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 34511122 = 1 ∧ iter 160 310600097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34511122 ↔ P 310600097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 47. -/
theorem cell3_meet : iter 94 34511122 = iter 94 310600097 := by
  decide +kernel
/-- Cell 4 at j = 3744: u = 19 + 3744*32 = 119827, B = 69020434, arrivals 207/207. -/
theorem cell4_arrivals :
    iter 207 69020434 = 1 ∧ iter 207 621183905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69020434 ↔ P 621183905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 8444. -/
theorem cell4_meet : iter 97 69020434 = iter 97 621183905 := by
  decide +kernel
/-- Cell 5 at j = 3744: u = 3 + 3744*64 = 239619, B = 138020626, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 138020626 = 1 ∧ iter 162 1242185633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138020626 ↔ P 1242185633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 52463882. -/
theorem cell5_meet : iter 22 138020626 = iter 22 1242185633 := by
  decide +kernel
/-- Cell 6 at j = 3744: u = 99 + 3744*128 = 479331, B = 276094738, arrivals 163/144. -/
theorem cell6_arrivals :
    iter 163 276094738 = 1 ∧ iter 144 2484852641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276094738 ↔ P 2484852641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 276094738 ≠ iter k 2484852641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3744: u = 35 + 3744*256 = 958499, B = 552095506, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 552095506 = 1 ∧ iter 210 4968859553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552095506 ↔ P 4968859553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55271891. -/
theorem cell7_meet : iter 16 552095506 = iter 16 4968859553 := by
  decide +kernel
/-- Cell 8 at j = 3744: u = 419 + 3744*512 = 1917347, B = 1104391954, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 1104391954 = 1 ∧ iter 89 9939527585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104391954 ↔ P 9939527585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 82922924. -/
theorem cell8_meet : iter 18 1104391954 = iter 18 9939527585 := by
  decide +kernel
/-- Cell 9 at j = 3744: u = 675 + 3744*1024 = 3834531, B = 2208689938, arrivals 128/166. -/
theorem cell9_arrivals :
    iter 128 2208689938 = 1 ∧ iter 166 19878209441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2208689938 ↔ P 19878209441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2208689938 = iter 165 19878209441 := by
  decide +kernel
/-- Cell 10 at j = 3744: u = 163 + 3744*2048 = 7667875, B = 4416696082, arrivals 148/205. -/
theorem cell10_arrivals :
    iter 148 4416696082 = 1 ∧ iter 205 39750264737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4416696082 ↔ P 39750264737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4416696082 ≠ iter k 39750264737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3744: u = 1187 + 3744*4096 = 15336611, B = 8833888018, arrivals 214/144. -/
theorem cell11_arrivals :
    iter 214 8833888018 = 1 ∧ iter 144 79504992161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8833888018 ↔ P 79504992161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 8833888018 = iter 213 79504992161 := by
  decide +kernel
/-- Cell 12 at j = 3744: u = 7331 + 3744*8192 = 30678179, B = 17670631186, arrivals 215/196. -/
theorem cell12_arrivals :
    iter 215 17670631186 = 1 ∧ iter 196 159035680673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17670631186 ↔ P 159035680673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17670631186 ≠ iter k 159035680673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3744: u = 3235 + 3744*16384 = 61344931, B = 35334680338, arrivals 170/146. -/
theorem cell13_arrivals :
    iter 170 35334680338 = 1 ∧ iter 146 318012123041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35334680338 ↔ P 318012123041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 35334680338 = iter 169 318012123041 := by
  decide +kernel
/-- Cell 14 at j = 3744: u = 11427 + 3744*32768 = 122694819, B = 70672215826, arrivals 163/236. -/
theorem cell14_arrivals :
    iter 163 70672215826 = 1 ∧ iter 236 636049942433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70672215826 ↔ P 636049942433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70672215826 ≠ iter k 636049942433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3744: u = 27811 + 3744*131072 = 490761379, B = 282678554386, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 282678554386 = 1 ∧ iter 135 2544106989473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282678554386 ↔ P 2544106989473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 2246150. -/
theorem cell16_meet : iter 74 282678554386 = iter 74 2544106989473 := by
  decide +kernel
/-- Cell 17 at j = 3744: u = 224419 + 3744*262144 = 981691555, B = 565454335762, arrivals 182/150. -/
theorem cell17_arrivals :
    iter 182 565454335762 = 1 ∧ iter 150 5089089021857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565454335762 ↔ P 5089089021857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 565454335762 = iter 181 5089089021857 := by
  decide +kernel
/-- Cell 18 at j = 3744: u = 93347 + 3744*524288 = 1963027619, B = 1130703908626, arrivals 137/221. -/
theorem cell18_arrivals :
    iter 137 1130703908626 = 1 ∧ iter 221 10176335177633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130703908626 ↔ P 10176335177633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1130703908626 = iter 220 10176335177633 := by
  decide +kernel
/-- Cell 28 at j = 3744: u = 409824419 + 3744*452984832 = 1696385035427, B = 977117780406034, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 977117780406034 = 1 ∧ iter 256 8794060023654305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977117780406034 ↔ P 8794060023654305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 232660980767. -/
theorem cell28_meet : iter 58 977117780406034 = iter 58 8794060023654305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3744: [1, 2, 6, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8626834 ≠ iter k 77641505 ∧
    iter k 17256466 ≠ iter k 155308193 ∧
    iter k 276094738 ≠ iter k 2484852641 ∧
    iter k 4416696082 ≠ iter k 39750264737 ∧
    iter k 17670631186 ≠ iter k 159035680673 ∧
    iter k 70672215826 ≠ iter k 636049942433 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3744
