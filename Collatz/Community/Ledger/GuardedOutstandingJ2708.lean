set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2708.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2708, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2708 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2708.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2708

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










/-- Cell 0 at j = 2708: u = 0 + 2708*2 = 5416, B = 3119698, arrivals 63/120. -/
theorem cell0_arrivals :
    iter 63 3119698 = 1 ∧ iter 120 28077281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3119698 ↔ P 28077281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3119698 ≠ iter k 28077281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2708: u = 1 + 2708*4 = 10833, B = 6239890, arrivals 56/121. -/
theorem cell1_arrivals :
    iter 56 6239890 = 1 ∧ iter 121 56159009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6239890 ↔ P 56159009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6239890 ≠ iter k 56159009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2708: u = 7 + 2708*8 = 21671, B = 12482578, arrivals 95/195. -/
theorem cell2_arrivals :
    iter 95 12482578 = 1 ∧ iter 195 112343201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12482578 ↔ P 112343201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 12482578 = iter 194 112343201 := by
  decide +kernel
/-- Cell 3 at j = 2708: u = 11 + 2708*16 = 43339, B = 24963346, arrivals 96/139. -/
theorem cell3_arrivals :
    iter 96 24963346 = 1 ∧ iter 139 224670113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24963346 ↔ P 224670113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24963346 ≠ iter k 224670113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2708: u = 19 + 2708*32 = 86675, B = 49924882, arrivals 97/124. -/
theorem cell4_arrivals :
    iter 97 49924882 = 1 ∧ iter 124 449323937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49924882 ↔ P 449323937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49924882 ≠ iter k 449323937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2708: u = 3 + 2708*64 = 173315, B = 99829522, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 99829522 = 1 ∧ iter 98 898465697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99829522 ↔ P 898465697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 23771. -/
theorem cell5_meet : iter 58 99829522 = iter 58 898465697 := by
  decide +kernel
/-- Cell 6 at j = 2708: u = 99 + 2708*128 = 346723, B = 199712530, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 199712530 = 1 ∧ iter 99 1797412769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199712530 ↔ P 1797412769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 444809. -/
theorem cell6_meet : iter 31 199712530 = iter 31 1797412769 := by
  decide +kernel
/-- Cell 7 at j = 2708: u = 35 + 2708*256 = 693283, B = 399331090, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 399331090 = 1 ∧ iter 100 3593979809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399331090 ↔ P 3593979809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39978200. -/
theorem cell7_meet : iter 16 399331090 = iter 16 3593979809 := by
  decide +kernel
/-- Cell 8 at j = 2708: u = 419 + 2708*512 = 1386915, B = 798863122, arrivals 136/63. -/
theorem cell8_arrivals :
    iter 136 798863122 = 1 ∧ iter 63 7189768097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798863122 ↔ P 7189768097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 798863122 ≠ iter k 7189768097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2708: u = 675 + 2708*1024 = 2773667, B = 1597632274, arrivals 167/129. -/
theorem cell9_arrivals :
    iter 167 1597632274 = 1 ∧ iter 129 14378690465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1597632274 ↔ P 14378690465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1597632274 = iter 166 14378690465 := by
  decide +kernel
/-- Cell 10 at j = 2708: u = 163 + 2708*2048 = 5546147, B = 3194580754, arrivals 103/198. -/
theorem cell10_arrivals :
    iter 103 3194580754 = 1 ∧ iter 198 28751226785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3194580754 ↔ P 28751226785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3194580754 ≠ iter k 28751226785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2708: u = 1187 + 2708*4096 = 11093155, B = 6389657362, arrivals 242/101. -/
theorem cell11_arrivals :
    iter 242 6389657362 = 1 ∧ iter 101 57506916257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6389657362 ↔ P 57506916257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6389657362 ≠ iter k 57506916257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2708: u = 7331 + 2708*8192 = 22191267, B = 12782169874, arrivals 113/105. -/
theorem cell12_arrivals :
    iter 113 12782169874 = 1 ∧ iter 105 115039528865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12782169874 ↔ P 115039528865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 112, value 2. -/
theorem cell12_meet : iter 112 12782169874 = iter 112 115039528865 := by
  decide +kernel
/-- Cell 13 at j = 2708: u = 3235 + 2708*16384 = 44371107, B = 25557757714, arrivals 217/201. -/
theorem cell13_arrivals :
    iter 217 25557757714 = 1 ∧ iter 201 230019819425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25557757714 ↔ P 230019819425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 25557757714 = iter 216 230019819425 := by
  decide +kernel
/-- Cell 14 at j = 2708: u = 11427 + 2708*32768 = 88747171, B = 51118370578, arrivals 218/142. -/
theorem cell14_arrivals :
    iter 218 51118370578 = 1 ∧ iter 142 460065335201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51118370578 ↔ P 460065335201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 51118370578 = iter 217 460065335201 := by
  decide +kernel
/-- Cell 16 at j = 2708: u = 27811 + 2708*131072 = 354970787, B = 204463173394, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 204463173394 = 1 ∧ iter 144 1840168560545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204463173394 ↔ P 1840168560545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 324198029. -/
theorem cell16_meet : iter 41 204463173394 = iter 41 1840168560545 := by
  decide +kernel
/-- Cell 17 at j = 2708: u = 224419 + 2708*262144 = 710110371, B = 409023573778, arrivals 137/237. -/
theorem cell17_arrivals :
    iter 137 409023573778 = 1 ∧ iter 237 3681212164001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409023573778 ↔ P 3681212164001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 409023573778 = iter 236 3681212164001 := by
  decide +kernel
/-- Cell 18 at j = 2708: u = 93347 + 2708*524288 = 1419865251, B = 817842384658, arrivals 138/238. -/
theorem cell18_arrivals :
    iter 138 817842384658 = 1 ∧ iter 238 7360581461921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817842384658 ↔ P 7360581461921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 237, value 2. -/
theorem cell18_meet : iter 237 817842384658 = iter 237 7360581461921 := by
  decide +kernel
/-- Cell 28 at j = 2708: u = 409824419 + 2708*452984832 = 1227092749475, B = 706805423697682, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 706805423697682 = 1 ∧ iter 235 6361248813279137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706805423697682 ↔ P 6361248813279137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 1595705393405. -/
theorem cell28_meet : iter 50 706805423697682 = iter 50 6361248813279137 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2708: [0, 1, 3, 4, 8, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3119698 ≠ iter k 28077281 ∧
    iter k 6239890 ≠ iter k 56159009 ∧
    iter k 24963346 ≠ iter k 224670113 ∧
    iter k 49924882 ≠ iter k 449323937 ∧
    iter k 798863122 ≠ iter k 7189768097 ∧
    iter k 3194580754 ≠ iter k 28751226785 ∧
    iter k 6389657362 ≠ iter k 57506916257 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2708
