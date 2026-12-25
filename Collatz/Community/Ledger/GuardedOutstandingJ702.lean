set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 702.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 702, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 702 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 702.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ702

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










/-- Cell 0 at j = 702: u = 0 + 702*2 = 1404, B = 808786, arrivals 115/115. -/
theorem cell0_arrivals :
    iter 115 808786 = 1 ∧ iter 115 7279073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808786 ↔ P 7279073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 64, value 59231. -/
theorem cell0_meet : iter 64 808786 = iter 64 7279073 := by
  decide +kernel
/-- Cell 1 at j = 702: u = 1 + 702*4 = 2809, B = 1618066, arrivals 130/135. -/
theorem cell1_arrivals :
    iter 130 1618066 = 1 ∧ iter 135 14562593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1618066 ↔ P 14562593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1618066 ≠ iter k 14562593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 702: u = 7 + 702*8 = 5623, B = 3238930, arrivals 155/174. -/
theorem cell2_arrivals :
    iter 155 3238930 = 1 ∧ iter 174 29150369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3238930 ↔ P 29150369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3238930 ≠ iter k 29150369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 702: u = 11 + 702*16 = 11243, B = 6476050, arrivals 118/175. -/
theorem cell3_arrivals :
    iter 118 6476050 = 1 ∧ iter 175 58284449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6476050 ↔ P 58284449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6476050 ≠ iter k 58284449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 702: u = 19 + 702*32 = 22483, B = 12950290, arrivals 138/176. -/
theorem cell4_arrivals :
    iter 138 12950290 = 1 ∧ iter 176 116552609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12950290 ↔ P 116552609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 175, value 2. -/
theorem cell4_meet : iter 175 12950290 = iter 175 116552609 := by
  decide +kernel
/-- Cell 5 at j = 702: u = 3 + 702*64 = 44931, B = 25880338, arrivals 112/196. -/
theorem cell5_arrivals :
    iter 112 25880338 = 1 ∧ iter 196 232923041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25880338 ↔ P 232923041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 25880338 = iter 195 232923041 := by
  decide +kernel
/-- Cell 6 at j = 702: u = 99 + 702*128 = 89955, B = 51814162, arrivals 135/140. -/
theorem cell6_arrivals :
    iter 135 51814162 = 1 ∧ iter 140 466327457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51814162 ↔ P 466327457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51814162 ≠ iter k 466327457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 702: u = 35 + 702*256 = 179747, B = 103534354, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 103534354 = 1 ∧ iter 160 931809185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103534354 ↔ P 931809185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 546599. -/
theorem cell7_meet : iter 25 103534354 = iter 25 931809185 := by
  decide +kernel
/-- Cell 8 at j = 702: u = 419 + 702*512 = 359843, B = 207269650, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 207269650 = 1 ∧ iter 161 1865426849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207269650 ↔ P 1865426849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 23344166. -/
theorem cell8_meet : iter 19 207269650 = iter 19 1865426849 := by
  decide +kernel
/-- Cell 9 at j = 702: u = 675 + 702*1024 = 719523, B = 414445330, arrivals 162/181. -/
theorem cell9_arrivals :
    iter 162 414445330 = 1 ∧ iter 181 3730007969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414445330 ↔ P 3730007969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 414445330 ≠ iter k 3730007969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 702: u = 163 + 702*2048 = 1437859, B = 828206866, arrivals 163/155. -/
theorem cell10_arrivals :
    iter 163 828206866 = 1 ∧ iter 155 7453861793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828206866 ↔ P 7453861793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 828206866 = iter 162 7453861793 := by
  decide +kernel
/-- Cell 11 at j = 702: u = 1187 + 702*4096 = 2876579, B = 1656909586, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 1656909586 = 1 ∧ iter 183 14912186273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1656909586 ↔ P 14912186273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 263018. -/
theorem cell11_meet : iter 57 1656909586 = iter 57 14912186273 := by
  decide +kernel
/-- Cell 12 at j = 702: u = 7331 + 702*8192 = 5758115, B = 3316674322, arrivals 92/146. -/
theorem cell12_arrivals :
    iter 92 3316674322 = 1 ∧ iter 146 29850068897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3316674322 ↔ P 29850068897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 3316674322 = iter 145 29850068897 := by
  decide +kernel
/-- Cell 13 at j = 702: u = 3235 + 702*16384 = 11504803, B = 6626766610, arrivals 166/166. -/
theorem cell13_arrivals :
    iter 166 6626766610 = 1 ∧ iter 166 59640899489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6626766610 ↔ P 59640899489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 31205. -/
theorem cell13_meet : iter 70 6626766610 = iter 70 59640899489 := by
  decide +kernel
/-- Cell 14 at j = 702: u = 11427 + 702*32768 = 23014563, B = 13256388370, arrivals 94/186. -/
theorem cell14_arrivals :
    iter 94 13256388370 = 1 ∧ iter 186 119307495329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13256388370 ↔ P 119307495329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 185, value 2. -/
theorem cell14_meet : iter 185 13256388370 = iter 185 119307495329 := by
  decide +kernel
/-- Cell 16 at j = 702: u = 27811 + 702*131072 = 92040355, B = 53015244562, arrivals 169/145. -/
theorem cell16_arrivals :
    iter 169 53015244562 = 1 ∧ iter 145 477137201057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53015244562 ↔ P 477137201057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 53015244562 = iter 168 477137201057 := by
  decide +kernel
/-- Cell 17 at j = 702: u = 224419 + 702*262144 = 184249507, B = 106127716114, arrivals 97/235. -/
theorem cell17_arrivals :
    iter 97 106127716114 = 1 ∧ iter 235 955149445025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106127716114 ↔ P 955149445025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 106127716114 = iter 234 955149445025 := by
  decide +kernel
/-- Cell 18 at j = 702: u = 93347 + 702*524288 = 368143523, B = 212050669330, arrivals 171/147. -/
theorem cell18_arrivals :
    iter 171 212050669330 = 1 ∧ iter 147 1908456023969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212050669330 ↔ P 1908456023969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 170, value 2. -/
theorem cell18_meet : iter 170 212050669330 = iter 170 1908456023969 := by
  decide +kernel
/-- Cell 28 at j = 702: u = 409824419 + 702*452984832 = 318405176483, B = 183401381654290, arrivals 260/260. -/
theorem cell28_arrivals :
    iter 260 183401381654290 = 1 ∧ iter 260 1650612434888609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183401381654290 ↔ P 1650612434888609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 303261131. -/
theorem cell28_meet : iter 62 183401381654290 = iter 62 1650612434888609 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 702: [1, 2, 3, 6, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1618066 ≠ iter k 14562593 ∧
    iter k 3238930 ≠ iter k 29150369 ∧
    iter k 6476050 ≠ iter k 58284449 ∧
    iter k 51814162 ≠ iter k 466327457 ∧
    iter k 414445330 ≠ iter k 3730007969 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ702
