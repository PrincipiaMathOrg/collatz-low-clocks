set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 847.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 847, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 847 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 847.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ847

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










/-- Cell 0 at j = 847: u = 0 + 847*2 = 1694, B = 975826, arrivals 85/85. -/
theorem cell0_arrivals :
    iter 85 975826 = 1 ∧ iter 85 8782433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975826 ↔ P 8782433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 3530. -/
theorem cell0_meet : iter 62 975826 = iter 62 8782433 := by
  decide +kernel
/-- Cell 1 at j = 847: u = 1 + 847*4 = 3389, B = 1952146, arrivals 121/121. -/
theorem cell1_arrivals :
    iter 121 1952146 = 1 ∧ iter 121 17569313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1952146 ↔ P 17569313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 1631. -/
theorem cell1_meet : iter 34 1952146 = iter 34 17569313 := by
  decide +kernel
/-- Cell 2 at j = 847: u = 7 + 847*8 = 6783, B = 3907090, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 3907090 = 1 ∧ iter 84 35163809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3907090 ↔ P 35163809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 165017. -/
theorem cell2_meet : iter 22 3907090 = iter 22 35163809 := by
  decide +kernel
/-- Cell 3 at j = 847: u = 11 + 847*16 = 13563, B = 7812370, arrivals 85/131. -/
theorem cell3_arrivals :
    iter 85 7812370 = 1 ∧ iter 131 70311329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7812370 ↔ P 70311329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 7812370 = iter 130 70311329 := by
  decide +kernel
/-- Cell 4 at j = 847: u = 19 + 847*32 = 27123, B = 15622930, arrivals 51/105. -/
theorem cell4_arrivals :
    iter 51 15622930 = 1 ∧ iter 105 140606369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15622930 ↔ P 140606369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 15622930 = iter 104 140606369 := by
  decide +kernel
/-- Cell 5 at j = 847: u = 3 + 847*64 = 54211, B = 31225618, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 31225618 = 1 ∧ iter 106 281030561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31225618 ↔ P 281030561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 74, value 2234. -/
theorem cell5_meet : iter 74 31225618 = iter 74 281030561 := by
  decide +kernel
/-- Cell 6 at j = 847: u = 99 + 847*128 = 108515, B = 62504722, arrivals 137/107. -/
theorem cell6_arrivals :
    iter 137 62504722 = 1 ∧ iter 107 562542497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62504722 ↔ P 562542497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 62504722 = iter 136 562542497 := by
  decide +kernel
/-- Cell 7 at j = 847: u = 35 + 847*256 = 216867, B = 124915474, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 124915474 = 1 ∧ iter 165 1124239265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124915474 ↔ P 1124239265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 28137719. -/
theorem cell7_meet : iter 18 124915474 = iter 18 1124239265 := by
  decide +kernel
/-- Cell 8 at j = 847: u = 419 + 847*512 = 434083, B = 250031890, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 250031890 = 1 ∧ iter 74 2250287009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250031890 ↔ P 2250287009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 1003520. -/
theorem cell8_meet : iter 46 250031890 = iter 46 2250287009 := by
  decide +kernel
/-- Cell 9 at j = 847: u = 675 + 847*1024 = 868003, B = 499969810, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 499969810 = 1 ∧ iter 167 4499728289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499969810 ↔ P 4499728289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 5938958. -/
theorem cell9_meet : iter 27 499969810 = iter 27 4499728289 := by
  decide +kernel
/-- Cell 10 at j = 847: u = 163 + 847*2048 = 1734819, B = 999255826, arrivals 95/214. -/
theorem cell10_arrivals :
    iter 95 999255826 = 1 ∧ iter 214 8993302433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999255826 ↔ P 8993302433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 999255826 ≠ iter k 8993302433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 847: u = 1187 + 847*4096 = 3470499, B = 1999007506, arrivals 96/158. -/
theorem cell11_arrivals :
    iter 96 1999007506 = 1 ∧ iter 158 17991067553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1999007506 ↔ P 17991067553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 1999007506 = iter 157 17991067553 := by
  decide +kernel
/-- Cell 12 at j = 847: u = 7331 + 847*8192 = 6945955, B = 4000870162, arrivals 151/208. -/
theorem cell12_arrivals :
    iter 151 4000870162 = 1 ∧ iter 208 36007831457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4000870162 ↔ P 36007831457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4000870162 ≠ iter k 36007831457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 847: u = 3235 + 847*16384 = 13880483, B = 7995158290, arrivals 144/128. -/
theorem cell13_arrivals :
    iter 144 7995158290 = 1 ∧ iter 128 71956424609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7995158290 ↔ P 71956424609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 7995158290 = iter 143 71956424609 := by
  decide +kernel
/-- Cell 14 at j = 847: u = 11427 + 847*32768 = 27765923, B = 15993171730, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 15993171730 = 1 ∧ iter 161 143938545569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15993171730 ↔ P 143938545569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 173. -/
theorem cell14_meet : iter 139 15993171730 = iter 139 143938545569 := by
  decide +kernel
/-- Cell 16 at j = 847: u = 27811 + 847*131072 = 111045795, B = 63962378002, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 63962378002 = 1 ∧ iter 101 575661402017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63962378002 ↔ P 575661402017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 1188506. -/
theorem cell16_meet : iter 49 63962378002 = iter 49 575661402017 := by
  decide +kernel
/-- Cell 17 at j = 847: u = 224419 + 847*262144 = 222260387, B = 128021982994, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 128021982994 = 1 ∧ iter 118 1152197846945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128021982994 ↔ P 1152197846945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 11. -/
theorem cell17_meet : iter 108 128021982994 = iter 108 1152197846945 := by
  decide +kernel
/-- Cell 18 at j = 847: u = 93347 + 847*524288 = 444165283, B = 255839203090, arrivals 165/103. -/
theorem cell18_arrivals :
    iter 165 255839203090 = 1 ∧ iter 103 2302552827809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255839203090 ↔ P 2302552827809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 255839203090 = iter 164 2302552827809 := by
  decide +kernel
/-- Cell 28 at j = 847: u = 409824419 + 847*452984832 = 384087977123, B = 221234674822930, arrivals 170/257. -/
theorem cell28_arrivals :
    iter 170 221234674822930 = 1 ∧ iter 257 1991112073406369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221234674822930 ↔ P 1991112073406369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 221234674822930 ≠ iter k 1991112073406369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 847: [10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 999255826 ≠ iter k 8993302433 ∧
    iter k 4000870162 ≠ iter k 36007831457 ∧
    iter k 221234674822930 ≠ iter k 1991112073406369 :=
  ⟨cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ847
