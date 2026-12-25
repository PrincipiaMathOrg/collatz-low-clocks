set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1431.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1431, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1431 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1431.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1431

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










/-- Cell 0 at j = 1431: u = 0 + 1431*2 = 2862, B = 1648594, arrivals 78/135. -/
theorem cell0_arrivals :
    iter 78 1648594 = 1 ∧ iter 135 14837345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1648594 ↔ P 14837345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1648594 ≠ iter k 14837345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1431: u = 1 + 1431*4 = 5725, B = 3297682, arrivals 117/220. -/
theorem cell1_arrivals :
    iter 117 3297682 = 1 ∧ iter 220 29679137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3297682 ↔ P 29679137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3297682 ≠ iter k 29679137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1431: u = 7 + 1431*8 = 11455, B = 6598162, arrivals 156/156. -/
theorem cell2_arrivals :
    iter 156 6598162 = 1 ∧ iter 156 59383457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6598162 ↔ P 59383457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 58, value 14141. -/
theorem cell2_meet : iter 58 6598162 = iter 58 59383457 := by
  decide +kernel
/-- Cell 3 at j = 1431: u = 11 + 1431*16 = 22907, B = 13194514, arrivals 146/146. -/
theorem cell3_arrivals :
    iter 146 13194514 = 1 ∧ iter 146 118750625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13194514 ↔ P 118750625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 103, value 2045. -/
theorem cell3_meet : iter 103 13194514 = iter 103 118750625 := by
  decide +kernel
/-- Cell 4 at j = 1431: u = 19 + 1431*32 = 45811, B = 26387218, arrivals 128/131. -/
theorem cell4_arrivals :
    iter 128 26387218 = 1 ∧ iter 131 237484961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26387218 ↔ P 237484961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26387218 ≠ iter k 237484961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1431: u = 3 + 1431*64 = 91587, B = 52754194, arrivals 83/159. -/
theorem cell5_arrivals :
    iter 83 52754194 = 1 ∧ iter 159 474787745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52754194 ↔ P 474787745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 52754194 = iter 158 474787745 := by
  decide +kernel
/-- Cell 6 at j = 1431: u = 99 + 1431*128 = 183267, B = 105561874, arrivals 103/84. -/
theorem cell6_arrivals :
    iter 103 105561874 = 1 ∧ iter 84 950056865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105561874 ↔ P 950056865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 105561874 ≠ iter k 950056865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1431: u = 35 + 1431*256 = 366371, B = 211029778, arrivals 215/169. -/
theorem cell7_arrivals :
    iter 215 211029778 = 1 ∧ iter 169 1899268001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211029778 ↔ P 1899268001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 214, value 2. -/
theorem cell7_meet : iter 214 211029778 = iter 214 1899268001 := by
  decide +kernel
/-- Cell 8 at j = 1431: u = 419 + 1431*512 = 733091, B = 422260498, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 422260498 = 1 ∧ iter 151 3800344481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422260498 ↔ P 3800344481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 15047633. -/
theorem cell8_meet : iter 27 422260498 = iter 27 3800344481 := by
  decide +kernel
/-- Cell 9 at j = 1431: u = 675 + 1431*1024 = 1466019, B = 844427026, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 844427026 = 1 ∧ iter 163 7599843233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844427026 ↔ P 7599843233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 1429805. -/
theorem cell9_meet : iter 52 844427026 = iter 52 7599843233 := by
  decide +kernel
/-- Cell 10 at j = 1431: u = 163 + 1431*2048 = 2930851, B = 1688170258, arrivals 88/218. -/
theorem cell10_arrivals :
    iter 88 1688170258 = 1 ∧ iter 218 15193532321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1688170258 ↔ P 15193532321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 217, value 2. -/
theorem cell10_meet : iter 217 1688170258 = iter 217 15193532321 := by
  decide +kernel
/-- Cell 11 at j = 1431: u = 1187 + 1431*4096 = 5862563, B = 3376836370, arrivals 146/108. -/
theorem cell11_arrivals :
    iter 146 3376836370 = 1 ∧ iter 108 30391527329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3376836370 ↔ P 30391527329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 3376836370 = iter 145 30391527329 := by
  decide +kernel
/-- Cell 12 at j = 1431: u = 7331 + 1431*8192 = 11730083, B = 6756527890, arrivals 155/193. -/
theorem cell12_arrivals :
    iter 155 6756527890 = 1 ∧ iter 193 60808751009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6756527890 ↔ P 60808751009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 192, value 2. -/
theorem cell12_meet : iter 192 6756527890 = iter 192 60808751009 := by
  decide +kernel
/-- Cell 13 at j = 1431: u = 3235 + 1431*16384 = 23448739, B = 13506473746, arrivals 175/156. -/
theorem cell13_arrivals :
    iter 175 13506473746 = 1 ∧ iter 156 121558263713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13506473746 ↔ P 121558263713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13506473746 ≠ iter k 121558263713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1431: u = 11427 + 1431*32768 = 46902435, B = 27015802642, arrivals 141/233. -/
theorem cell14_arrivals :
    iter 141 27015802642 = 1 ∧ iter 233 243142223777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27015802642 ↔ P 243142223777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 27015802642 = iter 232 243142223777 := by
  decide +kernel
/-- Cell 16 at j = 1431: u = 27811 + 1431*131072 = 187591843, B = 108052901650, arrivals 159/132. -/
theorem cell16_arrivals :
    iter 159 108052901650 = 1 ∧ iter 132 972476114849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108052901650 ↔ P 972476114849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 108052901650 ≠ iter k 972476114849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1431: u = 224419 + 1431*262144 = 375352483, B = 216203030290, arrivals 141/160. -/
theorem cell17_arrivals :
    iter 141 216203030290 = 1 ∧ iter 160 1945827272609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216203030290 ↔ P 1945827272609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 216203030290 ≠ iter k 1945827272609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1431: u = 93347 + 1431*524288 = 750349475, B = 432201297682, arrivals 96/226. -/
theorem cell18_arrivals :
    iter 96 432201297682 = 1 ∧ iter 226 3889811679137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432201297682 ↔ P 3889811679137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 432201297682 = iter 225 3889811679137 := by
  decide +kernel
/-- Cell 28 at j = 1431: u = 409824419 + 1431*452984832 = 648631119011, B = 373611524550418, arrivals 185/185. -/
theorem cell28_arrivals :
    iter 185 373611524550418 = 1 ∧ iter 185 3362503720953761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373611524550418 ↔ P 3362503720953761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 164927567. -/
theorem cell28_meet : iter 75 373611524550418 = iter 75 3362503720953761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1431: [0, 1, 4, 6, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1648594 ≠ iter k 14837345 ∧
    iter k 3297682 ≠ iter k 29679137 ∧
    iter k 26387218 ≠ iter k 237484961 ∧
    iter k 105561874 ≠ iter k 950056865 ∧
    iter k 13506473746 ≠ iter k 121558263713 ∧
    iter k 108052901650 ≠ iter k 972476114849 ∧
    iter k 216203030290 ≠ iter k 1945827272609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1431
