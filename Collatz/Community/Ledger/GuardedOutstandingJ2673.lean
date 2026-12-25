set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2673.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2673, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2673 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2673.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2673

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










/-- Cell 0 at j = 2673: u = 0 + 2673*2 = 5346, B = 3079378, arrivals 147/82. -/
theorem cell0_arrivals :
    iter 147 3079378 = 1 ∧ iter 82 27714401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3079378 ↔ P 27714401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3079378 ≠ iter k 27714401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2673: u = 1 + 2673*4 = 10693, B = 6159250, arrivals 56/110. -/
theorem cell1_arrivals :
    iter 56 6159250 = 1 ∧ iter 110 55433249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6159250 ↔ P 55433249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6159250 = iter 109 55433249 := by
  decide +kernel
/-- Cell 2 at j = 2673: u = 7 + 2673*8 = 21391, B = 12321298, arrivals 179/125. -/
theorem cell2_arrivals :
    iter 179 12321298 = 1 ∧ iter 125 110891681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12321298 ↔ P 110891681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 12321298 = iter 178 110891681 := by
  decide +kernel
/-- Cell 3 at j = 2673: u = 11 + 2673*16 = 42779, B = 24640786, arrivals 74/112. -/
theorem cell3_arrivals :
    iter 74 24640786 = 1 ∧ iter 112 221767073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24640786 ↔ P 221767073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 24640786 = iter 111 221767073 := by
  decide +kernel
/-- Cell 4 at j = 2673: u = 19 + 2673*32 = 85555, B = 49279762, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 49279762 = 1 ∧ iter 113 443517857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49279762 ↔ P 443517857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 351623. -/
theorem cell4_meet : iter 42 49279762 = iter 42 443517857 := by
  decide +kernel
/-- Cell 5 at j = 2673: u = 3 + 2673*64 = 171075, B = 98539282, arrivals 244/244. -/
theorem cell5_arrivals :
    iter 244 98539282 = 1 ∧ iter 244 886853537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98539282 ↔ P 886853537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 119995769. -/
theorem cell5_meet : iter 33 98539282 = iter 33 886853537 := by
  decide +kernel
/-- Cell 6 at j = 2673: u = 99 + 2673*128 = 342243, B = 197132050, arrivals 183/115. -/
theorem cell6_arrivals :
    iter 183 197132050 = 1 ∧ iter 115 1774188449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197132050 ↔ P 1774188449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 197132050 = iter 182 1774188449 := by
  decide +kernel
/-- Cell 7 at j = 2673: u = 35 + 2673*256 = 684323, B = 394170130, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 394170130 = 1 ∧ iter 154 3547531169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394170130 ↔ P 3547531169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 59192282. -/
theorem cell7_meet : iter 17 394170130 = iter 17 3547531169 := by
  decide +kernel
/-- Cell 8 at j = 2673: u = 419 + 2673*512 = 1368995, B = 788541202, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 788541202 = 1 ∧ iter 174 7096870817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788541202 ↔ P 7096870817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 66608291. -/
theorem cell8_meet : iter 21 788541202 = iter 21 7096870817 := by
  decide +kernel
/-- Cell 9 at j = 2673: u = 675 + 2673*1024 = 2737827, B = 1576988434, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1576988434 = 1 ∧ iter 156 14192895905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1576988434 ↔ P 14192895905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 66604322. -/
theorem cell9_meet : iter 22 1576988434 = iter 22 14192895905 := by
  decide +kernel
/-- Cell 10 at j = 2673: u = 163 + 2673*2048 = 5474467, B = 3153293074, arrivals 157/92. -/
theorem cell10_arrivals :
    iter 157 3153293074 = 1 ∧ iter 92 28379637665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3153293074 ↔ P 28379637665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3153293074 ≠ iter k 28379637665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2673: u = 1187 + 2673*4096 = 10949795, B = 6307082002, arrivals 120/261. -/
theorem cell11_arrivals :
    iter 120 6307082002 = 1 ∧ iter 261 56763738017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6307082002 ↔ P 56763738017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6307082002 ≠ iter k 56763738017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2673: u = 7331 + 2673*8192 = 21904547, B = 12617019154, arrivals 86/189. -/
theorem cell12_arrivals :
    iter 86 12617019154 = 1 ∧ iter 189 113553172385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12617019154 ↔ P 113553172385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12617019154 ≠ iter k 113553172385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2673: u = 3235 + 2673*16384 = 43797667, B = 25227456274, arrivals 160/168. -/
theorem cell13_arrivals :
    iter 160 25227456274 = 1 ∧ iter 168 227047106465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25227456274 ↔ P 227047106465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 25227456274 = iter 167 227047106465 := by
  decide +kernel
/-- Cell 14 at j = 2673: u = 11427 + 2673*32768 = 87600291, B = 50457767698, arrivals 226/191. -/
theorem cell14_arrivals :
    iter 226 50457767698 = 1 ∧ iter 191 454119909281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50457767698 ↔ P 454119909281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50457767698 ≠ iter k 454119909281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2673: u = 27811 + 2673*131072 = 350383267, B = 201820761874, arrivals 266/266. -/
theorem cell16_arrivals :
    iter 266 201820761874 = 1 ∧ iter 266 1816386856865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201820761874 ↔ P 1816386856865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 71112935. -/
theorem cell16_meet : iter 40 201820761874 = iter 40 1816386856865 := by
  decide +kernel
/-- Cell 17 at j = 2673: u = 224419 + 2673*262144 = 700935331, B = 403738750738, arrivals 183/140. -/
theorem cell17_arrivals :
    iter 183 403738750738 = 1 ∧ iter 140 3633648756641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403738750738 ↔ P 3633648756641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 403738750738 ≠ iter k 3633648756641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2673: u = 93347 + 2673*524288 = 1401515171, B = 807272738578, arrivals 141/230. -/
theorem cell18_arrivals :
    iter 141 807272738578 = 1 ∧ iter 230 7265454647201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807272738578 ↔ P 7265454647201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 807272738578 ≠ iter k 7265454647201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2673: u = 409824419 + 2673*452984832 = 1211238280355, B = 697673249484562, arrivals 319/319. -/
theorem cell28_arrivals :
    iter 319 697673249484562 = 1 ∧ iter 319 6279059245361057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697673249484562 ↔ P 6279059245361057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 109257764852. -/
theorem cell28_meet : iter 38 697673249484562 = iter 38 6279059245361057 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2673: [0, 10, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3079378 ≠ iter k 27714401 ∧
    iter k 3153293074 ≠ iter k 28379637665 ∧
    iter k 6307082002 ≠ iter k 56763738017 ∧
    iter k 12617019154 ≠ iter k 113553172385 ∧
    iter k 50457767698 ≠ iter k 454119909281 ∧
    iter k 403738750738 ≠ iter k 3633648756641 ∧
    iter k 807272738578 ≠ iter k 7265454647201 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2673
