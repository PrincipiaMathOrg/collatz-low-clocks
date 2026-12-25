set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1566.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1566, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1566 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1566.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1566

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










/-- Cell 0 at j = 1566: u = 0 + 1566*2 = 3132, B = 1804114, arrivals 113/113. -/
theorem cell0_arrivals :
    iter 113 1804114 = 1 ∧ iter 113 16237025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1804114 ↔ P 16237025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 867935. -/
theorem cell0_meet : iter 28 1804114 = iter 28 16237025 := by
  decide +kernel
/-- Cell 1 at j = 1566: u = 1 + 1566*4 = 6265, B = 3608722, arrivals 95/49. -/
theorem cell1_arrivals :
    iter 95 3608722 = 1 ∧ iter 49 32478497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3608722 ↔ P 32478497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 94, value 2. -/
theorem cell1_meet : iter 94 3608722 = iter 94 32478497 := by
  decide +kernel
/-- Cell 2 at j = 1566: u = 7 + 1566*8 = 12535, B = 7220242, arrivals 96/199. -/
theorem cell2_arrivals :
    iter 96 7220242 = 1 ∧ iter 199 64982177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7220242 ↔ P 64982177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7220242 ≠ iter k 64982177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1566: u = 11 + 1566*16 = 25067, B = 14438674, arrivals 192/192. -/
theorem cell3_arrivals :
    iter 192 14438674 = 1 ∧ iter 192 129948065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14438674 ↔ P 129948065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 1829459. -/
theorem cell3_meet : iter 22 14438674 = iter 22 129948065 := by
  decide +kernel
/-- Cell 4 at j = 1566: u = 19 + 1566*32 = 50131, B = 28875538, arrivals 52/155. -/
theorem cell4_arrivals :
    iter 52 28875538 = 1 ∧ iter 155 259879841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28875538 ↔ P 259879841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28875538 ≠ iter k 259879841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1566: u = 3 + 1566*64 = 100227, B = 57730834, arrivals 99/118. -/
theorem cell5_arrivals :
    iter 99 57730834 = 1 ∧ iter 118 519577505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57730834 ↔ P 519577505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57730834 ≠ iter k 519577505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1566: u = 99 + 1566*128 = 200547, B = 115515154, arrivals 122/84. -/
theorem cell6_arrivals :
    iter 122 115515154 = 1 ∧ iter 84 1039636385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115515154 ↔ P 1039636385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 115515154 = iter 121 1039636385 := by
  decide +kernel
/-- Cell 7 at j = 1566: u = 35 + 1566*256 = 400931, B = 230936338, arrivals 158/101. -/
theorem cell7_arrivals :
    iter 158 230936338 = 1 ∧ iter 101 2078427041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230936338 ↔ P 2078427041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 230936338 ≠ iter k 2078427041 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1566: u = 419 + 1566*512 = 802211, B = 462073618, arrivals 197/197. -/
theorem cell8_arrivals :
    iter 197 462073618 = 1 ∧ iter 197 4158662561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462073618 ↔ P 4158662561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 52041980. -/
theorem cell8_meet : iter 19 462073618 = iter 19 4158662561 := by
  decide +kernel
/-- Cell 9 at j = 1566: u = 675 + 1566*1024 = 1604259, B = 924053266, arrivals 160/206. -/
theorem cell9_arrivals :
    iter 160 924053266 = 1 ∧ iter 206 8316479393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924053266 ↔ P 8316479393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 205, value 2. -/
theorem cell9_meet : iter 205 924053266 = iter 205 8316479393 := by
  decide +kernel
/-- Cell 10 at j = 1566: u = 163 + 1566*2048 = 3207331, B = 1847422738, arrivals 104/180. -/
theorem cell10_arrivals :
    iter 104 1847422738 = 1 ∧ iter 180 16626804641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1847422738 ↔ P 16626804641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1847422738 = iter 179 16626804641 := by
  decide +kernel
/-- Cell 11 at j = 1566: u = 1187 + 1566*4096 = 6415523, B = 3695341330, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 3695341330 = 1 ∧ iter 124 33258071969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3695341330 ↔ P 33258071969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 98765102. -/
theorem cell11_meet : iter 29 3695341330 = iter 29 33258071969 := by
  decide +kernel
/-- Cell 12 at j = 1566: u = 7331 + 1566*8192 = 12836003, B = 7393537810, arrivals 163/144. -/
theorem cell12_arrivals :
    iter 163 7393537810 = 1 ∧ iter 144 66541840289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7393537810 ↔ P 66541840289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7393537810 ≠ iter k 66541840289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1566: u = 3235 + 1566*16384 = 25660579, B = 14780493586, arrivals 175/259. -/
theorem cell13_arrivals :
    iter 175 14780493586 = 1 ∧ iter 259 133024442273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14780493586 ↔ P 133024442273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 258, value 2. -/
theorem cell13_meet : iter 258 14780493586 = iter 258 133024442273 := by
  decide +kernel
/-- Cell 14 at j = 1566: u = 11427 + 1566*32768 = 51326115, B = 29563842322, arrivals 352/268. -/
theorem cell14_arrivals :
    iter 352 29563842322 = 1 ∧ iter 268 266074580897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29563842322 ↔ P 266074580897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 351, value 2. -/
theorem cell14_meet : iter 351 29563842322 = iter 351 266074580897 := by
  decide +kernel
/-- Cell 16 at j = 1566: u = 27811 + 1566*131072 = 205286563, B = 118245060370, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 118245060370 = 1 ∧ iter 194 1064205543329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118245060370 ↔ P 1064205543329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 127, value 2387. -/
theorem cell16_meet : iter 127 118245060370 = iter 127 1064205543329 := by
  decide +kernel
/-- Cell 17 at j = 1566: u = 224419 + 1566*262144 = 410741923, B = 236587347730, arrivals 168/233. -/
theorem cell17_arrivals :
    iter 168 236587347730 = 1 ∧ iter 233 2129286129569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236587347730 ↔ P 2129286129569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 236587347730 ≠ iter k 2129286129569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1566: u = 93347 + 1566*524288 = 821128355, B = 472969932562, arrivals 207/207. -/
theorem cell18_arrivals :
    iter 207 472969932562 = 1 ∧ iter 207 4256729393057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472969932562 ↔ P 4256729393057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 1307. -/
theorem cell18_meet : iter 95 472969932562 = iter 95 4256729393057 := by
  decide +kernel
/-- Cell 28 at j = 1566: u = 409824419 + 1566*452984832 = 709784071331, B = 408835625086738, arrivals 258/220. -/
theorem cell28_arrivals :
    iter 258 408835625086738 = 1 ∧ iter 220 3679520625780641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408835625086738 ↔ P 3679520625780641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 257, value 2. -/
theorem cell28_meet : iter 257 408835625086738 = iter 257 3679520625780641 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1566: [2, 4, 5, 7, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7220242 ≠ iter k 64982177 ∧
    iter k 28875538 ≠ iter k 259879841 ∧
    iter k 57730834 ≠ iter k 519577505 ∧
    iter k 230936338 ≠ iter k 2078427041 ∧
    iter k 7393537810 ≠ iter k 66541840289 ∧
    iter k 236587347730 ≠ iter k 2129286129569 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1566
