set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2133.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2133, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2133 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2133.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2133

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










/-- Cell 0 at j = 2133: u = 0 + 2133*2 = 4266, B = 2457298, arrivals 88/96. -/
theorem cell0_arrivals :
    iter 88 2457298 = 1 ∧ iter 96 22115681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2457298 ↔ P 22115681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2457298 = iter 95 22115681 := by
  decide +kernel
/-- Cell 1 at j = 2133: u = 1 + 2133*4 = 8533, B = 4915090, arrivals 135/89. -/
theorem cell1_arrivals :
    iter 135 4915090 = 1 ∧ iter 89 44235809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4915090 ↔ P 44235809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4915090 = iter 134 44235809 := by
  decide +kernel
/-- Cell 2 at j = 2133: u = 7 + 2133*8 = 17071, B = 9832978, arrivals 98/98. -/
theorem cell2_arrivals :
    iter 98 9832978 = 1 ∧ iter 98 88496801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9832978 ↔ P 88496801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 2342. -/
theorem cell2_meet : iter 58 9832978 = iter 58 88496801 := by
  decide +kernel
/-- Cell 3 at j = 2133: u = 11 + 2133*16 = 34139, B = 19664146, arrivals 99/91. -/
theorem cell3_arrivals :
    iter 99 19664146 = 1 ∧ iter 91 176977313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19664146 ↔ P 176977313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 98, value 2. -/
theorem cell3_meet : iter 98 19664146 = iter 98 176977313 := by
  decide +kernel
/-- Cell 4 at j = 2133: u = 19 + 2133*32 = 68275, B = 39326482, arrivals 65/146. -/
theorem cell4_arrivals :
    iter 65 39326482 = 1 ∧ iter 146 353938337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39326482 ↔ P 353938337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39326482 ≠ iter k 353938337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2133: u = 3 + 2133*64 = 136515, B = 78632722, arrivals 177/131. -/
theorem cell5_arrivals :
    iter 177 78632722 = 1 ∧ iter 131 707694497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78632722 ↔ P 707694497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 78632722 = iter 176 707694497 := by
  decide +kernel
/-- Cell 6 at j = 2133: u = 99 + 2133*128 = 273123, B = 157318930, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 157318930 = 1 ∧ iter 102 1415870369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157318930 ↔ P 1415870369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 3737468. -/
theorem cell6_meet : iter 26 157318930 = iter 26 1415870369 := by
  decide +kernel
/-- Cell 7 at j = 2133: u = 35 + 2133*256 = 546083, B = 314543890, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 314543890 = 1 ∧ iter 95 2830895009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314543890 ↔ P 2830895009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 69, value 2963. -/
theorem cell7_meet : iter 69 314543890 = iter 69 2830895009 := by
  decide +kernel
/-- Cell 8 at j = 2133: u = 419 + 2133*512 = 1092515, B = 629288722, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 629288722 = 1 ∧ iter 118 5663598497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629288722 ↔ P 5663598497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 602. -/
theorem cell8_meet : iter 104 629288722 = iter 104 5663598497 := by
  decide +kernel
/-- Cell 9 at j = 2133: u = 675 + 2133*1024 = 2184867, B = 1258483474, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1258483474 = 1 ∧ iter 151 11326351265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258483474 ↔ P 11326351265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 26576111. -/
theorem cell9_meet : iter 23 1258483474 = iter 23 11326351265 := by
  decide +kernel
/-- Cell 10 at j = 2133: u = 163 + 2133*2048 = 4368547, B = 2516283154, arrivals 136/106. -/
theorem cell10_arrivals :
    iter 136 2516283154 = 1 ∧ iter 106 22646548385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2516283154 ↔ P 22646548385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2516283154 = iter 135 22646548385 := by
  decide +kernel
/-- Cell 11 at j = 2133: u = 1187 + 2133*4096 = 8737955, B = 5033062162, arrivals 145/107. -/
theorem cell11_arrivals :
    iter 145 5033062162 = 1 ∧ iter 107 45297559457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5033062162 ↔ P 45297559457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5033062162 = iter 144 45297559457 := by
  decide +kernel
/-- Cell 12 at j = 2133: u = 7331 + 2133*8192 = 17480867, B = 10068979474, arrivals 165/295. -/
theorem cell12_arrivals :
    iter 165 10068979474 = 1 ∧ iter 295 90620815265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10068979474 ↔ P 90620815265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 294, value 2. -/
theorem cell12_meet : iter 294 10068979474 = iter 294 90620815265 := by
  decide +kernel
/-- Cell 13 at j = 2133: u = 3235 + 2133*16384 = 34950307, B = 20131376914, arrivals 158/123. -/
theorem cell13_arrivals :
    iter 158 20131376914 = 1 ∧ iter 123 181182392225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20131376914 ↔ P 181182392225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20131376914 ≠ iter k 181182392225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2133: u = 11427 + 2133*32768 = 69905571, B = 40265608978, arrivals 102/140. -/
theorem cell14_arrivals :
    iter 102 40265608978 = 1 ∧ iter 140 362390480801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40265608978 ↔ P 362390480801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 40265608978 = iter 139 362390480801 := by
  decide +kernel
/-- Cell 16 at j = 2133: u = 27811 + 2133*131072 = 279604387, B = 161052126994, arrivals 123/126. -/
theorem cell16_arrivals :
    iter 123 161052126994 = 1 ∧ iter 126 1449469142945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161052126994 ↔ P 1449469142945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 161052126994 ≠ iter k 1449469142945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2133: u = 224419 + 2133*262144 = 559377571, B = 322201480978, arrivals 143/189. -/
theorem cell17_arrivals :
    iter 143 322201480978 = 1 ∧ iter 189 2899813328801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322201480978 ↔ P 2899813328801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 322201480978 = iter 188 2899813328801 := by
  decide +kernel
/-- Cell 18 at j = 2133: u = 93347 + 2133*524288 = 1118399651, B = 644198199058, arrivals 255/228. -/
theorem cell18_arrivals :
    iter 255 644198199058 = 1 ∧ iter 228 5797783791521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644198199058 ↔ P 5797783791521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 644198199058 ≠ iter k 5797783791521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2133: u = 409824419 + 2133*452984832 = 966626471075, B = 556776847339282, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 556776847339282 = 1 ∧ iter 217 5010991626053537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556776847339282 ↔ P 5010991626053537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 10345648745. -/
theorem cell28_meet : iter 49 556776847339282 = iter 49 5010991626053537 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2133: [4, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39326482 ≠ iter k 353938337 ∧
    iter k 20131376914 ≠ iter k 181182392225 ∧
    iter k 161052126994 ≠ iter k 1449469142945 ∧
    iter k 644198199058 ≠ iter k 5797783791521 :=
  ⟨cell4_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2133
