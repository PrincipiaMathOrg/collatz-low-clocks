set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4056.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4056, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4056 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4056.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4056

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










/-- Cell 0 at j = 4056: u = 0 + 4056*2 = 8112, B = 4672594, arrivals 173/119. -/
theorem cell0_arrivals :
    iter 173 4672594 = 1 ∧ iter 119 42053345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4672594 ↔ P 42053345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4672594 = iter 172 42053345 := by
  decide +kernel
/-- Cell 1 at j = 4056: u = 1 + 4056*4 = 16225, B = 9345682, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9345682 = 1 ∧ iter 147 84111137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9345682 ↔ P 84111137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 470. -/
theorem cell1_meet : iter 65 9345682 = iter 65 84111137 := by
  decide +kernel
/-- Cell 2 at j = 4056: u = 7 + 4056*8 = 32455, B = 18694162, arrivals 102/213. -/
theorem cell2_arrivals :
    iter 102 18694162 = 1 ∧ iter 213 168247457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18694162 ↔ P 168247457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18694162 ≠ iter k 168247457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4056: u = 11 + 4056*16 = 64907, B = 37386514, arrivals 176/141. -/
theorem cell3_arrivals :
    iter 176 37386514 = 1 ∧ iter 141 336478625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37386514 ↔ P 336478625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37386514 ≠ iter k 336478625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4056: u = 19 + 4056*32 = 129811, B = 74771218, arrivals 123/150. -/
theorem cell4_arrivals :
    iter 123 74771218 = 1 ∧ iter 150 672940961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74771218 ↔ P 672940961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74771218 ≠ iter k 672940961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4056: u = 3 + 4056*64 = 259587, B = 149522194, arrivals 143/170. -/
theorem cell5_arrivals :
    iter 143 149522194 = 1 ∧ iter 170 1345699745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149522194 ↔ P 1345699745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149522194 ≠ iter k 1345699745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4056: u = 99 + 4056*128 = 519267, B = 299097874, arrivals 141/109. -/
theorem cell6_arrivals :
    iter 141 299097874 = 1 ∧ iter 109 2691880865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299097874 ↔ P 2691880865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 299097874 = iter 140 2691880865 := by
  decide +kernel
/-- Cell 7 at j = 4056: u = 35 + 4056*256 = 1038371, B = 598101778, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 598101778 = 1 ∧ iter 153 5382916001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598101778 ↔ P 5382916001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59877713. -/
theorem cell7_meet : iter 16 598101778 = iter 16 5382916001 := by
  decide +kernel
/-- Cell 8 at j = 4056: u = 419 + 4056*512 = 2077091, B = 1196404498, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1196404498 = 1 ∧ iter 127 10767640481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196404498 ↔ P 10767640481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 89831657. -/
theorem cell8_meet : iter 18 1196404498 = iter 18 10767640481 := by
  decide +kernel
/-- Cell 9 at j = 4056: u = 675 + 4056*1024 = 4154019, B = 2392715026, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 2392715026 = 1 ∧ iter 196 21534435233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2392715026 ↔ P 21534435233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 28422182. -/
theorem cell9_meet : iter 27 2392715026 = iter 27 21534435233 := by
  decide +kernel
/-- Cell 10 at j = 4056: u = 163 + 4056*2048 = 8306851, B = 4784746258, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 4784746258 = 1 ∧ iter 113 43062716321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4784746258 ↔ P 43062716321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 85, value 1505. -/
theorem cell10_meet : iter 85 4784746258 = iter 85 43062716321 := by
  decide +kernel
/-- Cell 11 at j = 4056: u = 1187 + 4056*4096 = 16614563, B = 9569988370, arrivals 184/138. -/
theorem cell11_arrivals :
    iter 184 9569988370 = 1 ∧ iter 138 86129895329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9569988370 ↔ P 86129895329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 9569988370 = iter 183 86129895329 := by
  decide +kernel
/-- Cell 12 at j = 4056: u = 7331 + 4056*8192 = 33234083, B = 19142831890, arrivals 158/177. -/
theorem cell12_arrivals :
    iter 158 19142831890 = 1 ∧ iter 177 172285487009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19142831890 ↔ P 172285487009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19142831890 ≠ iter k 172285487009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4056: u = 3235 + 4056*16384 = 66456739, B = 38279081746, arrivals 186/151. -/
theorem cell13_arrivals :
    iter 186 38279081746 = 1 ∧ iter 151 344511735713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38279081746 ↔ P 344511735713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38279081746 ≠ iter k 344511735713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4056: u = 11427 + 4056*32768 = 132918435, B = 76561018642, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 76561018642 = 1 ∧ iter 198 689049167777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76561018642 ↔ P 689049167777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 1281791. -/
theorem cell14_meet : iter 65 76561018642 = iter 65 689049167777 := by
  decide +kernel
/-- Cell 16 at j = 4056: u = 27811 + 4056*131072 = 531655843, B = 306233765650, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 306233765650 = 1 ∧ iter 119 2756103890849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306233765650 ↔ P 2756103890849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 77, value 33797. -/
theorem cell16_meet : iter 77 306233765650 = iter 77 2756103890849 := by
  decide +kernel
/-- Cell 17 at j = 4056: u = 224419 + 4056*262144 = 1063480483, B = 612564758290, arrivals 163/120. -/
theorem cell17_arrivals :
    iter 163 612564758290 = 1 ∧ iter 120 5513082824609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612564758290 ↔ P 5513082824609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 612564758290 ≠ iter k 5513082824609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4056: u = 93347 + 4056*524288 = 2126605475, B = 1224924753682, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1224924753682 = 1 ∧ iter 153 11024322783137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224924753682 ↔ P 11024322783137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 1622207. -/
theorem cell18_meet : iter 75 1224924753682 = iter 75 11024322783137 := by
  decide +kernel
/-- Cell 28 at j = 4056: u = 409824419 + 4056*452984832 = 1837716303011, B = 1058524590534418, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 1058524590534418 = 1 ∧ iter 158 9526721314809761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058524590534418 ↔ P 9526721314809761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 372978424352. -/
theorem cell28_meet : iter 40 1058524590534418 = iter 40 9526721314809761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4056: [2, 3, 4, 5, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18694162 ≠ iter k 168247457 ∧
    iter k 37386514 ≠ iter k 336478625 ∧
    iter k 74771218 ≠ iter k 672940961 ∧
    iter k 149522194 ≠ iter k 1345699745 ∧
    iter k 19142831890 ≠ iter k 172285487009 ∧
    iter k 38279081746 ≠ iter k 344511735713 ∧
    iter k 612564758290 ≠ iter k 5513082824609 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4056
