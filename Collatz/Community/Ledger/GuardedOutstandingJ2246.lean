set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2246.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2246, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2246 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2246.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2246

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










/-- Cell 0 at j = 2246: u = 0 + 2246*2 = 4492, B = 2587474, arrivals 96/104. -/
theorem cell0_arrivals :
    iter 96 2587474 = 1 ∧ iter 104 23287265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2587474 ↔ P 23287265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 2587474 = iter 103 23287265 := by
  decide +kernel
/-- Cell 1 at j = 2246: u = 1 + 2246*4 = 8985, B = 5175442, arrivals 86/208. -/
theorem cell1_arrivals :
    iter 86 5175442 = 1 ∧ iter 208 46578977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5175442 ↔ P 46578977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 207, value 2. -/
theorem cell1_meet : iter 207 5175442 = iter 207 46578977 := by
  decide +kernel
/-- Cell 2 at j = 2246: u = 7 + 2246*8 = 17975, B = 10353682, arrivals 71/209. -/
theorem cell2_arrivals :
    iter 71 10353682 = 1 ∧ iter 209 93183137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10353682 ↔ P 93183137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 208, value 2. -/
theorem cell2_meet : iter 208 10353682 = iter 208 93183137 := by
  decide +kernel
/-- Cell 3 at j = 2246: u = 11 + 2246*16 = 35947, B = 20705554, arrivals 202/121. -/
theorem cell3_arrivals :
    iter 202 20705554 = 1 ∧ iter 121 186349985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20705554 ↔ P 186349985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20705554 ≠ iter k 186349985 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2246: u = 19 + 2246*32 = 71891, B = 41409298, arrivals 70/100. -/
theorem cell4_arrivals :
    iter 70 41409298 = 1 ∧ iter 100 372683681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41409298 ↔ P 372683681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 41409298 = iter 99 372683681 := by
  decide +kernel
/-- Cell 5 at j = 2246: u = 3 + 2246*64 = 143747, B = 82798354, arrivals 128/109. -/
theorem cell5_arrivals :
    iter 128 82798354 = 1 ∧ iter 109 745185185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82798354 ↔ P 745185185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82798354 ≠ iter k 745185185 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2246: u = 99 + 2246*128 = 287587, B = 165650194, arrivals 102/194. -/
theorem cell6_arrivals :
    iter 102 165650194 = 1 ∧ iter 194 1490851745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165650194 ↔ P 1490851745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 165650194 = iter 193 1490851745 := by
  decide +kernel
/-- Cell 7 at j = 2246: u = 35 + 2246*256 = 575011, B = 331206418, arrivals 103/111. -/
theorem cell7_arrivals :
    iter 103 331206418 = 1 ∧ iter 111 2980857761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331206418 ↔ P 2980857761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 110, value 2. -/
theorem cell7_meet : iter 110 331206418 = iter 110 2980857761 := by
  decide +kernel
/-- Cell 8 at j = 2246: u = 419 + 2246*512 = 1150371, B = 662613778, arrivals 104/112. -/
theorem cell8_arrivals :
    iter 104 662613778 = 1 ∧ iter 112 5963524001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662613778 ↔ P 5963524001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 111, value 2. -/
theorem cell8_meet : iter 111 662613778 = iter 111 5963524001 := by
  decide +kernel
/-- Cell 9 at j = 2246: u = 675 + 2246*1024 = 2300579, B = 1325133586, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1325133586 = 1 ∧ iter 127 11926202273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1325133586 ↔ P 11926202273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 1262108. -/
theorem cell9_meet : iter 56 1325133586 = iter 56 11926202273 := by
  decide +kernel
/-- Cell 10 at j = 2246: u = 163 + 2246*2048 = 4599971, B = 2649583378, arrivals 114/228. -/
theorem cell10_arrivals :
    iter 114 2649583378 = 1 ∧ iter 228 23846250401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2649583378 ↔ P 23846250401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 227, value 2. -/
theorem cell10_meet : iter 227 2649583378 = iter 227 23846250401 := by
  decide +kernel
/-- Cell 11 at j = 2246: u = 1187 + 2246*4096 = 9200803, B = 5299662610, arrivals 96/96. -/
theorem cell11_arrivals :
    iter 96 5299662610 = 1 ∧ iter 96 47696963489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5299662610 ↔ P 47696963489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 5546. -/
theorem cell11_meet : iter 69 5299662610 = iter 69 47696963489 := by
  decide +kernel
/-- Cell 12 at j = 2246: u = 7331 + 2246*8192 = 18406563, B = 10602180370, arrivals 108/219. -/
theorem cell12_arrivals :
    iter 108 10602180370 = 1 ∧ iter 219 95419623329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10602180370 ↔ P 95419623329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10602180370 ≠ iter k 95419623329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2246: u = 3235 + 2246*16384 = 36801699, B = 21197778706, arrivals 117/166. -/
theorem cell13_arrivals :
    iter 117 21197778706 = 1 ∧ iter 166 190780008353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21197778706 ↔ P 190780008353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21197778706 ≠ iter k 190780008353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2246: u = 11427 + 2246*32768 = 73608355, B = 42398412562, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 42398412562 = 1 ∧ iter 118 381585713057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42398412562 ↔ P 381585713057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 2363456. -/
theorem cell14_meet : iter 49 42398412562 = iter 49 381585713057 := by
  decide +kernel
/-- Cell 16 at j = 2246: u = 27811 + 2246*131072 = 294415523, B = 169583341330, arrivals 196/215. -/
theorem cell16_arrivals :
    iter 196 169583341330 = 1 ∧ iter 215 1526250071969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169583341330 ↔ P 1526250071969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 169583341330 ≠ iter k 1526250071969 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2246: u = 224419 + 2246*262144 = 588999843, B = 339263909650, arrivals 132/224. -/
theorem cell17_arrivals :
    iter 132 339263909650 = 1 ∧ iter 224 3053375186849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339263909650 ↔ P 3053375186849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 339263909650 = iter 223 3053375186849 := by
  decide +kernel
/-- Cell 18 at j = 2246: u = 93347 + 2246*524288 = 1177644195, B = 678323056402, arrivals 160/225. -/
theorem cell18_arrivals :
    iter 160 678323056402 = 1 ∧ iter 225 6104907507617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678323056402 ↔ P 6104907507617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 678323056402 ≠ iter k 6104907507617 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2246: u = 409824419 + 2246*452984832 = 1017813757091, B = 586260724084498, arrivals 211/314. -/
theorem cell28_arrivals :
    iter 211 586260724084498 = 1 ∧ iter 314 5276346516760481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586260724084498 ↔ P 5276346516760481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 586260724084498 ≠ iter k 5276346516760481 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2246: [3, 5, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20705554 ≠ iter k 186349985 ∧
    iter k 82798354 ≠ iter k 745185185 ∧
    iter k 10602180370 ≠ iter k 95419623329 ∧
    iter k 21197778706 ≠ iter k 190780008353 ∧
    iter k 169583341330 ≠ iter k 1526250071969 ∧
    iter k 678323056402 ≠ iter k 6104907507617 ∧
    iter k 586260724084498 ≠ iter k 5276346516760481 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2246
