set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 681.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 681, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 681 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 681.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ681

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










/-- Cell 0 at j = 681: u = 0 + 681*2 = 1362, B = 784594, arrivals 88/88. -/
theorem cell0_arrivals :
    iter 88 784594 = 1 ∧ iter 88 7061345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784594 ↔ P 7061345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 200. -/
theorem cell0_meet : iter 69 784594 = iter 69 7061345 := by
  decide +kernel
/-- Cell 1 at j = 681: u = 1 + 681*4 = 2725, B = 1569682, arrivals 70/89. -/
theorem cell1_arrivals :
    iter 70 1569682 = 1 ∧ iter 89 14127137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1569682 ↔ P 14127137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1569682 ≠ iter k 14127137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 681: u = 7 + 681*8 = 5455, B = 3142162, arrivals 55/128. -/
theorem cell2_arrivals :
    iter 55 3142162 = 1 ∧ iter 128 28279457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3142162 ↔ P 28279457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3142162 ≠ iter k 28279457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 681: u = 11 + 681*16 = 10907, B = 6282514, arrivals 156/148. -/
theorem cell3_arrivals :
    iter 156 6282514 = 1 ∧ iter 148 56542625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6282514 ↔ P 56542625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 6282514 = iter 155 56542625 := by
  decide +kernel
/-- Cell 4 at j = 681: u = 19 + 681*32 = 21811, B = 12563218, arrivals 195/92. -/
theorem cell4_arrivals :
    iter 195 12563218 = 1 ∧ iter 92 113068961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12563218 ↔ P 113068961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12563218 ≠ iter k 113068961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 681: u = 3 + 681*64 = 43587, B = 25106194, arrivals 93/150. -/
theorem cell5_arrivals :
    iter 93 25106194 = 1 ∧ iter 150 225955745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25106194 ↔ P 225955745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25106194 ≠ iter k 225955745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 681: u = 99 + 681*128 = 87267, B = 50265874, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 50265874 = 1 ∧ iter 132 452392865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50265874 ↔ P 452392865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 12737918. -/
theorem cell6_meet : iter 21 50265874 = iter 21 452392865 := by
  decide +kernel
/-- Cell 7 at j = 681: u = 35 + 681*256 = 174371, B = 100437778, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 100437778 = 1 ∧ iter 95 903940001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100437778 ↔ P 903940001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 15082679. -/
theorem cell7_meet : iter 17 100437778 = iter 17 903940001 := by
  decide +kernel
/-- Cell 8 at j = 681: u = 419 + 681*512 = 349091, B = 201076498, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 201076498 = 1 ∧ iter 99 1809688481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201076498 ↔ P 1809688481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 11323325. -/
theorem cell8_meet : iter 20 201076498 = iter 20 1809688481 := by
  decide +kernel
/-- Cell 9 at j = 681: u = 675 + 681*1024 = 698019, B = 402059026, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 402059026 = 1 ∧ iter 173 3618531233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402059026 ↔ P 3618531233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 11320679. -/
theorem cell9_meet : iter 21 402059026 = iter 21 3618531233 := by
  decide +kernel
/-- Cell 10 at j = 681: u = 163 + 681*2048 = 1394851, B = 803434258, arrivals 98/98. -/
theorem cell10_arrivals :
    iter 98 803434258 = 1 ∧ iter 98 7230908321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803434258 ↔ P 7230908321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 30, value 3578888. -/
theorem cell10_meet : iter 30 803434258 = iter 30 7230908321 := by
  decide +kernel
/-- Cell 11 at j = 681: u = 1187 + 681*4096 = 2790563, B = 1607364370, arrivals 80/175. -/
theorem cell11_arrivals :
    iter 80 1607364370 = 1 ∧ iter 175 14466279329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1607364370 ↔ P 14466279329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1607364370 ≠ iter k 14466279329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 681: u = 7331 + 681*8192 = 5586083, B = 3217583890, arrivals 119/268. -/
theorem cell12_arrivals :
    iter 119 3217583890 = 1 ∧ iter 268 28958255009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3217583890 ↔ P 28958255009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3217583890 ≠ iter k 28958255009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 681: u = 3235 + 681*16384 = 11160739, B = 6428585746, arrivals 177/115. -/
theorem cell13_arrivals :
    iter 177 6428585746 = 1 ∧ iter 115 57857271713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6428585746 ↔ P 57857271713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 6428585746 = iter 176 57857271713 := by
  decide +kernel
/-- Cell 14 at j = 681: u = 11427 + 681*32768 = 22326435, B = 12860026642, arrivals 159/132. -/
theorem cell14_arrivals :
    iter 159 12860026642 = 1 ∧ iter 132 115740239777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12860026642 ↔ P 115740239777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12860026642 ≠ iter k 115740239777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 681: u = 27811 + 681*131072 = 89287843, B = 51429797650, arrivals 115/180. -/
theorem cell16_arrivals :
    iter 115 51429797650 = 1 ∧ iter 180 462868178849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51429797650 ↔ P 462868178849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 51429797650 ≠ iter k 462868178849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 681: u = 224419 + 681*262144 = 178744483, B = 102956822290, arrivals 181/170. -/
theorem cell17_arrivals :
    iter 181 102956822290 = 1 ∧ iter 170 926611400609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102956822290 ↔ P 926611400609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 102956822290 ≠ iter k 926611400609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 681: u = 93347 + 681*524288 = 357133475, B = 205708881682, arrivals 182/220. -/
theorem cell18_arrivals :
    iter 182 205708881682 = 1 ∧ iter 220 1851379935137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205708881682 ↔ P 1851379935137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 205708881682 = iter 219 1851379935137 := by
  decide +kernel
/-- Cell 28 at j = 681: u = 409824419 + 681*452984832 = 308892495011, B = 177922077126418, arrivals 214/214. -/
theorem cell28_arrivals :
    iter 214 177922077126418 = 1 ∧ iter 214 1601298694137761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177922077126418 ↔ P 1601298694137761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 55726282982. -/
theorem cell28_meet : iter 37 177922077126418 = iter 37 1601298694137761 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 681: [1, 2, 4, 5, 11, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1569682 ≠ iter k 14127137 ∧
    iter k 3142162 ≠ iter k 28279457 ∧
    iter k 12563218 ≠ iter k 113068961 ∧
    iter k 25106194 ≠ iter k 225955745 ∧
    iter k 1607364370 ≠ iter k 14466279329 ∧
    iter k 3217583890 ≠ iter k 28958255009 ∧
    iter k 12860026642 ≠ iter k 115740239777 ∧
    iter k 51429797650 ≠ iter k 462868178849 ∧
    iter k 102956822290 ≠ iter k 926611400609 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ681
