set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1696.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1696, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1696 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1696.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1696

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










/-- Cell 0 at j = 1696: u = 0 + 1696*2 = 3392, B = 1953874, arrivals 102/86. -/
theorem cell0_arrivals :
    iter 102 1953874 = 1 ∧ iter 86 17584865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1953874 ↔ P 17584865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 1953874 = iter 101 17584865 := by
  decide +kernel
/-- Cell 1 at j = 1696: u = 1 + 1696*4 = 6785, B = 3908242, arrivals 122/225. -/
theorem cell1_arrivals :
    iter 122 3908242 = 1 ∧ iter 225 35174177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3908242 ↔ P 35174177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3908242 ≠ iter k 35174177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1696: u = 7 + 1696*8 = 13575, B = 7819282, arrivals 123/161. -/
theorem cell2_arrivals :
    iter 123 7819282 = 1 ∧ iter 161 70373537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7819282 ↔ P 70373537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 160, value 2. -/
theorem cell2_meet : iter 160 7819282 = iter 160 70373537 := by
  decide +kernel
/-- Cell 3 at j = 1696: u = 11 + 1696*16 = 27147, B = 15636754, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 15636754 = 1 ∧ iter 105 140730785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15636754 ↔ P 140730785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 264467. -/
theorem cell3_meet : iter 36 15636754 = iter 36 140730785 := by
  decide +kernel
/-- Cell 4 at j = 1696: u = 19 + 1696*32 = 54291, B = 31271698, arrivals 144/209. -/
theorem cell4_arrivals :
    iter 144 31271698 = 1 ∧ iter 209 281445281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31271698 ↔ P 281445281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31271698 ≠ iter k 281445281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1696: u = 3 + 1696*64 = 108547, B = 62523154, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 62523154 = 1 ∧ iter 88 562708385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62523154 ↔ P 562708385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 23766068. -/
theorem cell5_meet : iter 22 62523154 = iter 22 562708385 := by
  decide +kernel
/-- Cell 6 at j = 1696: u = 99 + 1696*128 = 217187, B = 125099794, arrivals 138/165. -/
theorem cell6_arrivals :
    iter 138 125099794 = 1 ∧ iter 165 1125898145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125099794 ↔ P 1125898145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125099794 ≠ iter k 1125898145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1696: u = 35 + 1696*256 = 434211, B = 250105618, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 250105618 = 1 ∧ iter 147 2250950561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250105618 ↔ P 2250950561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25038803. -/
theorem cell7_meet : iter 16 250105618 = iter 16 2250950561 := by
  decide +kernel
/-- Cell 8 at j = 1696: u = 419 + 1696*512 = 868771, B = 500412178, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 500412178 = 1 ∧ iter 156 4503709601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500412178 ↔ P 4503709601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 37573292. -/
theorem cell8_meet : iter 18 500412178 = iter 18 4503709601 := by
  decide +kernel
/-- Cell 9 at j = 1696: u = 675 + 1696*1024 = 1737379, B = 1000730386, arrivals 149/149. -/
theorem cell9_arrivals :
    iter 149 1000730386 = 1 ∧ iter 149 9006573473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000730386 ↔ P 9006573473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 61, value 9929. -/
theorem cell9_meet : iter 61 1000730386 = iter 61 9006573473 := by
  decide +kernel
/-- Cell 10 at j = 1696: u = 163 + 1696*2048 = 3473571, B = 2000776978, arrivals 131/223. -/
theorem cell10_arrivals :
    iter 131 2000776978 = 1 ∧ iter 223 18006992801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2000776978 ↔ P 18006992801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 222, value 2. -/
theorem cell10_meet : iter 222 2000776978 = iter 222 18006992801 := by
  decide +kernel
/-- Cell 11 at j = 1696: u = 1187 + 1696*4096 = 6948003, B = 4002049810, arrivals 132/113. -/
theorem cell11_arrivals :
    iter 132 4002049810 = 1 ∧ iter 113 36018448289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4002049810 ↔ P 36018448289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4002049810 ≠ iter k 36018448289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1696: u = 7331 + 1696*8192 = 13900963, B = 8006954770, arrivals 160/282. -/
theorem cell12_arrivals :
    iter 160 8006954770 = 1 ∧ iter 282 72062592929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8006954770 ↔ P 72062592929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 281, value 2. -/
theorem cell12_meet : iter 281 8006954770 = iter 281 72062592929 := by
  decide +kernel
/-- Cell 13 at j = 1696: u = 3235 + 1696*16384 = 27790499, B = 16007327506, arrivals 153/115. -/
theorem cell13_arrivals :
    iter 153 16007327506 = 1 ∧ iter 115 144065947553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16007327506 ↔ P 144065947553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 2. -/
theorem cell13_meet : iter 152 16007327506 = iter 152 144065947553 := by
  decide +kernel
/-- Cell 14 at j = 1696: u = 11427 + 1696*32768 = 55585955, B = 32017510162, arrivals 97/97. -/
theorem cell14_arrivals :
    iter 97 32017510162 = 1 ∧ iter 97 288157591457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32017510162 ↔ P 288157591457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 476480. -/
theorem cell14_meet : iter 62 32017510162 = iter 62 288157591457 := by
  decide +kernel
/-- Cell 16 at j = 1696: u = 27811 + 1696*131072 = 222325923, B = 128059731730, arrivals 183/221. -/
theorem cell16_arrivals :
    iter 183 128059731730 = 1 ∧ iter 221 1152537585569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128059731730 ↔ P 1152537585569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 128059731730 = iter 220 1152537585569 := by
  decide +kernel
/-- Cell 17 at j = 1696: u = 224419 + 1696*262144 = 444820643, B = 256216690450, arrivals 157/165. -/
theorem cell17_arrivals :
    iter 157 256216690450 = 1 ∧ iter 165 2305950214049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256216690450 ↔ P 2305950214049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 256216690450 = iter 164 2305950214049 := by
  decide +kernel
/-- Cell 18 at j = 1696: u = 93347 + 1696*524288 = 889285795, B = 512228618002, arrivals 231/185. -/
theorem cell18_arrivals :
    iter 231 512228618002 = 1 ∧ iter 185 4610057562017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512228618002 ↔ P 4610057562017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 512228618002 = iter 230 4610057562017 := by
  decide +kernel
/-- Cell 28 at j = 1696: u = 409824419 + 1696*452984832 = 768672099491, B = 442755129306898, arrivals 139/350. -/
theorem cell28_arrivals :
    iter 139 442755129306898 = 1 ∧ iter 350 3984796163762081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442755129306898 ↔ P 3984796163762081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 442755129306898 ≠ iter k 3984796163762081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1696: [1, 4, 6, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3908242 ≠ iter k 35174177 ∧
    iter k 31271698 ≠ iter k 281445281 ∧
    iter k 125099794 ≠ iter k 1125898145 ∧
    iter k 4002049810 ≠ iter k 36018448289 ∧
    iter k 442755129306898 ≠ iter k 3984796163762081 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1696
