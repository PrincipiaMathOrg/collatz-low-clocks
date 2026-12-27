set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 566.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 566, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 566 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 566.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ566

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










/-- Cell 0 at j = 566: u = 0 + 566*2 = 1132, B = 652114, arrivals 140/113. -/
theorem cell0_arrivals :
    iter 140 652114 = 1 ∧ iter 113 5869025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652114 ↔ P 5869025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 652114 ≠ iter k 5869025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 566: u = 1 + 566*4 = 2265, B = 1304722, arrivals 65/103. -/
theorem cell1_arrivals :
    iter 65 1304722 = 1 ∧ iter 103 11742497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1304722 ↔ P 11742497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 102, value 2. -/
theorem cell1_meet : iter 102 1304722 = iter 102 11742497 := by
  decide +kernel
/-- Cell 2 at j = 566: u = 7 + 566*8 = 4535, B = 2612242, arrivals 85/104. -/
theorem cell2_arrivals :
    iter 85 2612242 = 1 ∧ iter 104 23510177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2612242 ↔ P 23510177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2612242 ≠ iter k 23510177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 566: u = 11 + 566*16 = 9067, B = 5222674, arrivals 143/105. -/
theorem cell3_arrivals :
    iter 143 5222674 = 1 ∧ iter 105 47004065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5222674 ↔ P 47004065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 5222674 = iter 142 47004065 := by
  decide +kernel
/-- Cell 4 at j = 566: u = 19 + 566*32 = 18131, B = 10443538, arrivals 133/125. -/
theorem cell4_arrivals :
    iter 133 10443538 = 1 ∧ iter 125 93991841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10443538 ↔ P 93991841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 10443538 = iter 132 93991841 := by
  decide +kernel
/-- Cell 5 at j = 566: u = 3 + 566*64 = 36227, B = 20866834, arrivals 69/202. -/
theorem cell5_arrivals :
    iter 69 20866834 = 1 ∧ iter 202 187801505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20866834 ↔ P 187801505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20866834 ≠ iter k 187801505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 566: u = 99 + 566*128 = 72547, B = 41787154, arrivals 157/70. -/
theorem cell6_arrivals :
    iter 157 41787154 = 1 ∧ iter 70 376084385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41787154 ↔ P 376084385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 41787154 ≠ iter k 376084385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 566: u = 35 + 566*256 = 144931, B = 83480338, arrivals 139/128. -/
theorem cell7_arrivals :
    iter 139 83480338 = 1 ∧ iter 128 751323041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83480338 ↔ P 751323041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 83480338 ≠ iter k 751323041 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 566: u = 419 + 566*512 = 290211, B = 167161618, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 167161618 = 1 ∧ iter 110 1504454561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167161618 ↔ P 1504454561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 10052363. -/
theorem cell8_meet : iter 31 167161618 = iter 31 1504454561 := by
  decide +kernel
/-- Cell 9 at j = 566: u = 675 + 566*1024 = 580259, B = 334229266, arrivals 130/195. -/
theorem cell9_arrivals :
    iter 130 334229266 = 1 ∧ iter 195 3008063393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334229266 ↔ P 3008063393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 334229266 ≠ iter k 3008063393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 566: u = 163 + 566*2048 = 1159331, B = 667774738, arrivals 74/142. -/
theorem cell10_arrivals :
    iter 74 667774738 = 1 ∧ iter 142 6009972641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667774738 ↔ P 6009972641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 667774738 = iter 141 6009972641 := by
  decide +kernel
/-- Cell 11 at j = 566: u = 1187 + 566*4096 = 2319523, B = 1336045330, arrivals 97/113. -/
theorem cell11_arrivals :
    iter 97 1336045330 = 1 ∧ iter 113 12024407969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1336045330 ↔ P 12024407969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 112, value 2. -/
theorem cell11_meet : iter 112 1336045330 = iter 112 12024407969 := by
  decide +kernel
/-- Cell 12 at j = 566: u = 7331 + 566*8192 = 4644003, B = 2674945810, arrivals 171/225. -/
theorem cell12_arrivals :
    iter 171 2674945810 = 1 ∧ iter 225 24074512289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2674945810 ↔ P 24074512289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 224, value 2. -/
theorem cell12_meet : iter 224 2674945810 = iter 224 24074512289 := by
  decide +kernel
/-- Cell 13 at j = 566: u = 3235 + 566*16384 = 9276579, B = 5343309586, arrivals 199/218. -/
theorem cell13_arrivals :
    iter 199 5343309586 = 1 ∧ iter 218 48089786273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5343309586 ↔ P 48089786273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5343309586 ≠ iter k 48089786273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 566: u = 11427 + 566*32768 = 18558115, B = 10689474322, arrivals 116/227. -/
theorem cell14_arrivals :
    iter 116 10689474322 = 1 ∧ iter 227 96205268897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10689474322 ↔ P 96205268897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10689474322 ≠ iter k 96205268897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 566: u = 27811 + 566*131072 = 74214563, B = 42747588370, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 42747588370 = 1 ∧ iter 145 384728295329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42747588370 ↔ P 384728295329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 107110451. -/
theorem cell16_meet : iter 34 42747588370 = iter 34 384728295329 := by
  decide +kernel
/-- Cell 17 at j = 566: u = 224419 + 566*262144 = 148597923, B = 85592403730, arrivals 165/230. -/
theorem cell17_arrivals :
    iter 165 85592403730 = 1 ∧ iter 230 770331633569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85592403730 ↔ P 770331633569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 85592403730 ≠ iter k 770331633569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 566: u = 93347 + 566*524288 = 296840355, B = 170980044562, arrivals 177/177. -/
theorem cell18_arrivals :
    iter 177 170980044562 = 1 ∧ iter 177 1538820401057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170980044562 ↔ P 1538820401057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 20081999. -/
theorem cell18_meet : iter 40 170980044562 = iter 40 1538820401057 := by
  decide +kernel
/-- Cell 28 at j = 566: u = 409824419 + 566*452984832 = 256799239331, B = 147916361854738, arrivals 247/372. -/
theorem cell28_arrivals :
    iter 247 147916361854738 = 1 ∧ iter 372 1331247256692641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147916361854738 ↔ P 1331247256692641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 147916361854738 ≠ iter k 1331247256692641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 566: [0, 2, 5, 6, 7, 9, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 652114 ≠ iter k 5869025 ∧
    iter k 2612242 ≠ iter k 23510177 ∧
    iter k 20866834 ≠ iter k 187801505 ∧
    iter k 41787154 ≠ iter k 376084385 ∧
    iter k 83480338 ≠ iter k 751323041 ∧
    iter k 334229266 ≠ iter k 3008063393 ∧
    iter k 5343309586 ≠ iter k 48089786273 ∧
    iter k 10689474322 ≠ iter k 96205268897 ∧
    iter k 85592403730 ≠ iter k 770331633569 ∧
    iter k 147916361854738 ≠ iter k 1331247256692641 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ566
