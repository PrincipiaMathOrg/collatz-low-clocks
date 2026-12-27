set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2398.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2398, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2398 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2398.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2398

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










/-- Cell 0 at j = 2398: u = 0 + 2398*2 = 4796, B = 2762578, arrivals 169/188. -/
theorem cell0_arrivals :
    iter 169 2762578 = 1 ∧ iter 188 24863201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2762578 ↔ P 24863201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2762578 ≠ iter k 24863201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2398: u = 1 + 2398*4 = 9593, B = 5525650, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5525650 = 1 ∧ iter 94 49730849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5525650 ↔ P 49730849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 18461. -/
theorem cell1_meet : iter 32 5525650 = iter 32 49730849 := by
  decide +kernel
/-- Cell 2 at j = 2398: u = 7 + 2398*8 = 19191, B = 11054098, arrivals 87/114. -/
theorem cell2_arrivals :
    iter 87 11054098 = 1 ∧ iter 114 99486881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11054098 ↔ P 99486881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11054098 ≠ iter k 99486881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2398: u = 11 + 2398*16 = 38379, B = 22106386, arrivals 115/172. -/
theorem cell3_arrivals :
    iter 115 22106386 = 1 ∧ iter 172 198957473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22106386 ↔ P 198957473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22106386 ≠ iter k 198957473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2398: u = 19 + 2398*32 = 76755, B = 44210962, arrivals 135/97. -/
theorem cell4_arrivals :
    iter 135 44210962 = 1 ∧ iter 97 397898657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44210962 ↔ P 397898657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 44210962 = iter 134 397898657 := by
  decide +kernel
/-- Cell 5 at j = 2398: u = 3 + 2398*64 = 153475, B = 88401682, arrivals 128/144. -/
theorem cell5_arrivals :
    iter 128 88401682 = 1 ∧ iter 144 795615137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88401682 ↔ P 795615137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 88401682 = iter 143 795615137 := by
  decide +kernel
/-- Cell 6 at j = 2398: u = 99 + 2398*128 = 307043, B = 176856850, arrivals 80/137. -/
theorem cell6_arrivals :
    iter 80 176856850 = 1 ∧ iter 137 1591711649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176856850 ↔ P 1591711649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176856850 ≠ iter k 1591711649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2398: u = 35 + 2398*256 = 613923, B = 353619730, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 353619730 = 1 ∧ iter 92 3182577569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353619730 ↔ P 3182577569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 590699. -/
theorem cell7_meet : iter 33 353619730 = iter 33 3182577569 := by
  decide +kernel
/-- Cell 8 at j = 2398: u = 419 + 2398*512 = 1228195, B = 707440402, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 707440402 = 1 ∧ iter 131 6366963617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707440402 ↔ P 6366963617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 79676912. -/
theorem cell8_meet : iter 19 707440402 = iter 19 6366963617 := by
  decide +kernel
/-- Cell 9 at j = 2398: u = 675 + 2398*1024 = 2456227, B = 1414786834, arrivals 83/197. -/
theorem cell9_arrivals :
    iter 83 1414786834 = 1 ∧ iter 197 12733081505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1414786834 ↔ P 12733081505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 196, value 2. -/
theorem cell9_meet : iter 196 1414786834 = iter 196 12733081505 := by
  decide +kernel
/-- Cell 10 at j = 2398: u = 163 + 2398*2048 = 4911267, B = 2828889874, arrivals 133/244. -/
theorem cell10_arrivals :
    iter 133 2828889874 = 1 ∧ iter 244 25460008865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2828889874 ↔ P 25460008865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2828889874 ≠ iter k 25460008865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2398: u = 1187 + 2398*4096 = 9823395, B = 5658275602, arrivals 188/188. -/
theorem cell11_arrivals :
    iter 188 5658275602 = 1 ∧ iter 188 50924480417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5658275602 ↔ P 50924480417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 44808383. -/
theorem cell11_meet : iter 26 5658275602 = iter 26 50924480417 := by
  decide +kernel
/-- Cell 12 at j = 2398: u = 7331 + 2398*8192 = 19651747, B = 11319406354, arrivals 124/238. -/
theorem cell12_arrivals :
    iter 124 11319406354 = 1 ∧ iter 238 101874657185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11319406354 ↔ P 101874657185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 237, value 2. -/
theorem cell12_meet : iter 237 11319406354 = iter 237 101874657185 := by
  decide +kernel
/-- Cell 13 at j = 2398: u = 3235 + 2398*16384 = 39292067, B = 22632230674, arrivals 201/220. -/
theorem cell13_arrivals :
    iter 201 22632230674 = 1 ∧ iter 220 203690076065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22632230674 ↔ P 203690076065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22632230674 ≠ iter k 203690076065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2398: u = 11427 + 2398*32768 = 78589091, B = 45267316498, arrivals 145/229. -/
theorem cell14_arrivals :
    iter 145 45267316498 = 1 ∧ iter 229 407405848481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45267316498 ↔ P 407405848481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 45267316498 = iter 228 407405848481 := by
  decide +kernel
/-- Cell 16 at j = 2398: u = 27811 + 2398*131072 = 314338467, B = 181058957074, arrivals 123/250. -/
theorem cell16_arrivals :
    iter 123 181058957074 = 1 ∧ iter 250 1629530613665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181058957074 ↔ P 1629530613665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 181058957074 ≠ iter k 1629530613665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2398: u = 224419 + 2398*262144 = 628845731, B = 362215141138, arrivals 148/213. -/
theorem cell17_arrivals :
    iter 148 362215141138 = 1 ∧ iter 213 3259936270241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362215141138 ↔ P 3259936270241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 362215141138 ≠ iter k 3259936270241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2398: u = 93347 + 2398*524288 = 1257335971, B = 724225519378, arrivals 130/271. -/
theorem cell18_arrivals :
    iter 130 724225519378 = 1 ∧ iter 271 6518029674401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724225519378 ↔ P 6518029674401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 724225519378 ≠ iter k 6518029674401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2398: u = 409824419 + 2398*452984832 = 1086667451555, B = 625920452095762, arrivals 322/425. -/
theorem cell28_arrivals :
    iter 322 625920452095762 = 1 ∧ iter 425 5633284068861857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625920452095762 ↔ P 5633284068861857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 625920452095762 ≠ iter k 5633284068861857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2398: [0, 2, 3, 6, 10, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2762578 ≠ iter k 24863201 ∧
    iter k 11054098 ≠ iter k 99486881 ∧
    iter k 22106386 ≠ iter k 198957473 ∧
    iter k 176856850 ≠ iter k 1591711649 ∧
    iter k 2828889874 ≠ iter k 25460008865 ∧
    iter k 22632230674 ≠ iter k 203690076065 ∧
    iter k 181058957074 ≠ iter k 1629530613665 ∧
    iter k 362215141138 ≠ iter k 3259936270241 ∧
    iter k 724225519378 ≠ iter k 6518029674401 ∧
    iter k 625920452095762 ≠ iter k 5633284068861857 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2398
