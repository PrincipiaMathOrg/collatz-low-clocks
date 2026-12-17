set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 78.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 78, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 78 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 78.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ78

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










/-- Cell 0 at j = 78: u = 0 + 78*2 = 156, B = 89938, arrivals 134/172. -/
theorem cell0_arrivals :
    iter 134 89938 = 1 ∧ iter 172 809441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89938 ↔ P 809441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 171, value 2. -/
theorem cell0_meet : iter 171 89938 = iter 171 809441 := by
  decide +kernel
/-- Cell 1 at j = 78: u = 1 + 78*4 = 313, B = 180370, arrivals 135/46. -/
theorem cell1_arrivals :
    iter 135 180370 = 1 ∧ iter 46 1623329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180370 ↔ P 1623329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 180370 ≠ iter k 1623329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 78: u = 7 + 78*8 = 631, B = 363538, arrivals 71/98. -/
theorem cell2_arrivals :
    iter 71 363538 = 1 ∧ iter 98 3271841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363538 ↔ P 3271841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 363538 ≠ iter k 3271841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 78: u = 11 + 78*16 = 1259, B = 725266, arrivals 175/137. -/
theorem cell3_arrivals :
    iter 175 725266 = 1 ∧ iter 137 6527393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725266 ↔ P 6527393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 725266 = iter 174 6527393 := by
  decide +kernel
/-- Cell 4 at j = 78: u = 19 + 78*32 = 2515, B = 1448722, arrivals 100/146. -/
theorem cell4_arrivals :
    iter 100 1448722 = 1 ∧ iter 146 13038497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1448722 ↔ P 13038497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 1448722 = iter 145 13038497 := by
  decide +kernel
/-- Cell 5 at j = 78: u = 3 + 78*64 = 4995, B = 2877202, arrivals 177/82. -/
theorem cell5_arrivals :
    iter 177 2877202 = 1 ∧ iter 82 25894817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2877202 ↔ P 25894817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2877202 ≠ iter k 25894817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 78: u = 99 + 78*128 = 10083, B = 5807890, arrivals 67/83. -/
theorem cell6_arrivals :
    iter 67 5807890 = 1 ∧ iter 83 52271009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5807890 ↔ P 52271009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 2. -/
theorem cell6_meet : iter 82 5807890 = iter 82 52271009 := by
  decide +kernel
/-- Cell 7 at j = 78: u = 35 + 78*256 = 20003, B = 11521810, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 11521810 = 1 ∧ iter 95 103696289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11521810 ↔ P 103696289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 162209. -/
theorem cell7_meet : iter 22 11521810 = iter 22 103696289 := by
  decide +kernel
/-- Cell 8 at j = 78: u = 419 + 78*512 = 40355, B = 23244562, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 23244562 = 1 ∧ iter 150 209201057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23244562 ↔ P 209201057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 2617967. -/
theorem cell8_meet : iter 19 23244562 = iter 19 209201057 := by
  decide +kernel
/-- Cell 9 at j = 78: u = 675 + 78*1024 = 80547, B = 46395154, arrivals 143/162. -/
theorem cell9_arrivals :
    iter 143 46395154 = 1 ∧ iter 162 417556385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46395154 ↔ P 417556385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 46395154 ≠ iter k 417556385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 78: u = 163 + 78*2048 = 159907, B = 92106514, arrivals 144/136. -/
theorem cell10_arrivals :
    iter 144 92106514 = 1 ∧ iter 136 828958625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92106514 ↔ P 828958625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 92106514 = iter 143 828958625 := by
  decide +kernel
/-- Cell 11 at j = 78: u = 1187 + 78*4096 = 320675, B = 184708882, arrivals 126/145. -/
theorem cell11_arrivals :
    iter 126 184708882 = 1 ∧ iter 145 1662379937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184708882 ↔ P 1662379937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 184708882 ≠ iter k 1662379937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 78: u = 7331 + 78*8192 = 646307, B = 372272914, arrivals 81/119. -/
theorem cell12_arrivals :
    iter 81 372272914 = 1 ∧ iter 119 3350456225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372272914 ↔ P 3350456225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 118, value 2. -/
theorem cell12_meet : iter 118 372272914 = iter 118 3350456225 := by
  decide +kernel
/-- Cell 13 at j = 78: u = 3235 + 78*16384 = 1281187, B = 737963794, arrivals 93/109. -/
theorem cell13_arrivals :
    iter 93 737963794 = 1 ∧ iter 109 6641674145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737963794 ↔ P 6641674145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 2. -/
theorem cell13_meet : iter 108 737963794 = iter 108 6641674145 := by
  decide +kernel
/-- Cell 14 at j = 78: u = 11427 + 78*32768 = 2567331, B = 1478782738, arrivals 91/110. -/
theorem cell14_arrivals :
    iter 91 1478782738 = 1 ∧ iter 110 13309044641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1478782738 ↔ P 13309044641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1478782738 ≠ iter k 13309044641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 78: u = 27811 + 78*131072 = 10251427, B = 5904822034, arrivals 234/134. -/
theorem cell16_arrivals :
    iter 234 5904822034 = 1 ∧ iter 134 53143398305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5904822034 ↔ P 53143398305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 5904822034 = iter 233 53143398305 := by
  decide +kernel
/-- Cell 17 at j = 78: u = 224419 + 78*262144 = 20671651, B = 11906871058, arrivals 86/235. -/
theorem cell17_arrivals :
    iter 86 11906871058 = 1 ∧ iter 235 107161839521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11906871058 ↔ P 107161839521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 11906871058 ≠ iter k 107161839521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 78: u = 93347 + 78*524288 = 40987811, B = 23608979218, arrivals 152/163. -/
theorem cell18_arrivals :
    iter 152 23608979218 = 1 ∧ iter 163 212480812961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23608979218 ↔ P 212480812961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 23608979218 ≠ iter k 212480812961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 78: u = 409824419 + 78*452984832 = 35742641315, B = 20587761397522, arrivals 195/217. -/
theorem cell28_arrivals :
    iter 195 20587761397522 = 1 ∧ iter 217 185289852577697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20587761397522 ↔ P 185289852577697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 20587761397522 = iter 216 185289852577697 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 78: [1, 2, 5, 9, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 180370 ≠ iter k 1623329 ∧
    iter k 363538 ≠ iter k 3271841 ∧
    iter k 2877202 ≠ iter k 25894817 ∧
    iter k 46395154 ≠ iter k 417556385 ∧
    iter k 184708882 ≠ iter k 1662379937 ∧
    iter k 1478782738 ≠ iter k 13309044641 ∧
    iter k 11906871058 ≠ iter k 107161839521 ∧
    iter k 23608979218 ≠ iter k 212480812961 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ78
