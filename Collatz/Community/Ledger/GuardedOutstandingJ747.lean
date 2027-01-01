set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 747.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 747, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 747 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 747.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ747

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










/-- Cell 0 at j = 747: u = 0 + 747*2 = 1494, B = 860626, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 860626 = 1 ∧ iter 142 7745633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860626 ↔ P 7745633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 5690. -/
theorem cell0_meet : iter 96 860626 = iter 96 7745633 := by
  decide +kernel
/-- Cell 1 at j = 747: u = 1 + 747*4 = 2989, B = 1721746, arrivals 67/143. -/
theorem cell1_arrivals :
    iter 67 1721746 = 1 ∧ iter 143 15495713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1721746 ↔ P 15495713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 1721746 = iter 142 15495713 := by
  decide +kernel
/-- Cell 2 at j = 747: u = 7 + 747*8 = 5983, B = 3446290, arrivals 106/144. -/
theorem cell2_arrivals :
    iter 106 3446290 = 1 ∧ iter 144 31016609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3446290 ↔ P 31016609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 3446290 = iter 143 31016609 := by
  decide +kernel
/-- Cell 3 at j = 747: u = 11 + 747*16 = 11963, B = 6890770, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 6890770 = 1 ∧ iter 118 62016929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6890770 ↔ P 62016929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 4610. -/
theorem cell3_meet : iter 47 6890770 = iter 47 62016929 := by
  decide +kernel
/-- Cell 4 at j = 747: u = 19 + 747*32 = 23923, B = 13779730, arrivals 73/108. -/
theorem cell4_arrivals :
    iter 73 13779730 = 1 ∧ iter 108 124017569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13779730 ↔ P 124017569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13779730 ≠ iter k 124017569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 747: u = 3 + 747*64 = 47811, B = 27539218, arrivals 128/74. -/
theorem cell5_arrivals :
    iter 128 27539218 = 1 ∧ iter 74 247852961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27539218 ↔ P 247852961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 27539218 = iter 127 247852961 := by
  decide +kernel
/-- Cell 6 at j = 747: u = 99 + 747*128 = 95715, B = 55131922, arrivals 83/110. -/
theorem cell6_arrivals :
    iter 83 55131922 = 1 ∧ iter 110 496187297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55131922 ↔ P 496187297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 55131922 ≠ iter k 496187297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 747: u = 35 + 747*256 = 191267, B = 110169874, arrivals 214/214. -/
theorem cell7_arrivals :
    iter 214 110169874 = 1 ∧ iter 214 991528865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110169874 ↔ P 991528865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 55836479. -/
theorem cell7_meet : iter 20 110169874 = iter 20 991528865 := by
  decide +kernel
/-- Cell 8 at j = 747: u = 419 + 747*512 = 382883, B = 220540690, arrivals 112/150. -/
theorem cell8_arrivals :
    iter 112 220540690 = 1 ∧ iter 150 1984866209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220540690 ↔ P 1984866209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 220540690 = iter 149 1984866209 := by
  decide +kernel
/-- Cell 9 at j = 747: u = 675 + 747*1024 = 765603, B = 440987410, arrivals 216/113. -/
theorem cell9_arrivals :
    iter 216 440987410 = 1 ∧ iter 113 3968886689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440987410 ↔ P 3968886689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 440987410 ≠ iter k 3968886689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 747: u = 163 + 747*2048 = 1530019, B = 881291026, arrivals 171/152. -/
theorem cell10_arrivals :
    iter 171 881291026 = 1 ∧ iter 152 7931619233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881291026 ↔ P 7931619233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 881291026 ≠ iter k 7931619233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 747: u = 1187 + 747*4096 = 3060899, B = 1763077906, arrivals 172/199. -/
theorem cell11_arrivals :
    iter 172 1763077906 = 1 ∧ iter 199 15867701153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1763077906 ↔ P 15867701153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1763077906 ≠ iter k 15867701153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 747: u = 7331 + 747*8192 = 6126755, B = 3529010962, arrivals 154/192. -/
theorem cell12_arrivals :
    iter 154 3529010962 = 1 ∧ iter 192 31761098657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3529010962 ↔ P 31761098657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 3529010962 = iter 191 31761098657 := by
  decide +kernel
/-- Cell 13 at j = 747: u = 3235 + 747*16384 = 12242083, B = 7051439890, arrivals 155/90. -/
theorem cell13_arrivals :
    iter 155 7051439890 = 1 ∧ iter 90 63462959009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7051439890 ↔ P 63462959009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7051439890 ≠ iter k 63462959009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 747: u = 11427 + 747*32768 = 24489123, B = 14105734930, arrivals 137/175. -/
theorem cell14_arrivals :
    iter 137 14105734930 = 1 ∧ iter 175 126951614369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14105734930 ↔ P 126951614369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 14105734930 = iter 174 126951614369 := by
  decide +kernel
/-- Cell 16 at j = 747: u = 27811 + 747*131072 = 97938595, B = 56412630802, arrivals 223/223. -/
theorem cell16_arrivals :
    iter 223 56412630802 = 1 ∧ iter 223 507713677217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56412630802 ↔ P 507713677217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 170390. -/
theorem cell16_meet : iter 96 56412630802 = iter 96 507713677217 := by
  decide +kernel
/-- Cell 17 at j = 747: u = 224419 + 747*262144 = 196045987, B = 112922488594, arrivals 121/197. -/
theorem cell17_arrivals :
    iter 121 112922488594 = 1 ∧ iter 197 1016302397345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112922488594 ↔ P 1016302397345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 112922488594 = iter 196 1016302397345 := by
  decide +kernel
/-- Cell 18 at j = 747: u = 93347 + 747*524288 = 391736483, B = 225640214290, arrivals 168/244. -/
theorem cell18_arrivals :
    iter 168 225640214290 = 1 ∧ iter 244 2030761928609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225640214290 ↔ P 2030761928609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 225640214290 = iter 243 2030761928609 := by
  decide +kernel
/-- Cell 28 at j = 747: u = 409824419 + 747*452984832 = 338789493923, B = 195142748499730, arrivals 203/241. -/
theorem cell28_arrivals :
    iter 203 195142748499730 = 1 ∧ iter 241 1756284736497569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195142748499730 ↔ P 1756284736497569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 195142748499730 = iter 240 1756284736497569 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 747: [4, 6, 9, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13779730 ≠ iter k 124017569 ∧
    iter k 55131922 ≠ iter k 496187297 ∧
    iter k 440987410 ≠ iter k 3968886689 ∧
    iter k 881291026 ≠ iter k 7931619233 ∧
    iter k 1763077906 ≠ iter k 15867701153 ∧
    iter k 7051439890 ≠ iter k 63462959009 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ747
