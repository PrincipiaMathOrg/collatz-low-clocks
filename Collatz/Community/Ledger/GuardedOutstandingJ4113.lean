set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4113.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4113, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4113 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4113.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4113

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










/-- Cell 0 at j = 4113: u = 0 + 4113*2 = 8226, B = 4738258, arrivals 100/257. -/
theorem cell0_arrivals :
    iter 100 4738258 = 1 ∧ iter 257 42644321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4738258 ↔ P 42644321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4738258 ≠ iter k 42644321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4113: u = 1 + 4113*4 = 16453, B = 9477010, arrivals 147/155. -/
theorem cell1_arrivals :
    iter 147 9477010 = 1 ∧ iter 155 85293089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9477010 ↔ P 85293089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9477010 = iter 154 85293089 := by
  decide +kernel
/-- Cell 2 at j = 4113: u = 7 + 4113*8 = 32911, B = 18956818, arrivals 86/259. -/
theorem cell2_arrivals :
    iter 86 18956818 = 1 ∧ iter 259 170611361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18956818 ↔ P 170611361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18956818 ≠ iter k 170611361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4113: u = 11 + 4113*16 = 65819, B = 37911826, arrivals 176/87. -/
theorem cell3_arrivals :
    iter 176 37911826 = 1 ∧ iter 87 341206433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37911826 ↔ P 341206433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37911826 ≠ iter k 341206433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4113: u = 19 + 4113*32 = 131635, B = 75821842, arrivals 120/88. -/
theorem cell4_arrivals :
    iter 120 75821842 = 1 ∧ iter 88 682396577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75821842 ↔ P 682396577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 75821842 = iter 119 682396577 := by
  decide +kernel
/-- Cell 5 at j = 4113: u = 3 + 4113*64 = 263235, B = 151623442, arrivals 178/94. -/
theorem cell5_arrivals :
    iter 178 151623442 = 1 ∧ iter 94 1364610977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151623442 ↔ P 1364610977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 151623442 = iter 177 1364610977 := by
  decide +kernel
/-- Cell 6 at j = 4113: u = 99 + 4113*128 = 526563, B = 303300370, arrivals 90/133. -/
theorem cell6_arrivals :
    iter 90 303300370 = 1 ∧ iter 133 2729703329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303300370 ↔ P 2729703329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303300370 ≠ iter k 2729703329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4113: u = 35 + 4113*256 = 1052963, B = 606506770, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 606506770 = 1 ∧ iter 91 5458560929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606506770 ↔ P 5458560929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 91078742. -/
theorem cell7_meet : iter 17 606506770 = iter 17 5458560929 := by
  decide +kernel
/-- Cell 8 at j = 4113: u = 419 + 4113*512 = 2106275, B = 1213214482, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1213214482 = 1 ∧ iter 181 10918930337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213214482 ↔ P 10918930337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 4070. -/
theorem cell8_meet : iter 80 1213214482 = iter 80 10918930337 := by
  decide +kernel
/-- Cell 9 at j = 4113: u = 675 + 4113*1024 = 4212387, B = 2426334994, arrivals 125/93. -/
theorem cell9_arrivals :
    iter 125 2426334994 = 1 ∧ iter 93 21837014945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2426334994 ↔ P 21837014945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 2426334994 = iter 124 21837014945 := by
  decide +kernel
/-- Cell 10 at j = 4113: u = 163 + 4113*2048 = 8423587, B = 4851986194, arrivals 202/202. -/
theorem cell10_arrivals :
    iter 202 4851986194 = 1 ∧ iter 202 43667875745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4851986194 ↔ P 43667875745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 1040951. -/
theorem cell10_meet : iter 74 4851986194 = iter 74 43667875745 := by
  decide +kernel
/-- Cell 11 at j = 4113: u = 1187 + 4113*4096 = 16848035, B = 9704468242, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9704468242 = 1 ∧ iter 184 87340214177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9704468242 ↔ P 87340214177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 656531750. -/
theorem cell11_meet : iter 34 9704468242 = iter 34 87340214177 := by
  decide +kernel
/-- Cell 12 at j = 4113: u = 7331 + 4113*8192 = 33701027, B = 19411791634, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 19411791634 = 1 ∧ iter 128 174706124705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19411791634 ↔ P 174706124705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 16434245. -/
theorem cell12_meet : iter 53 19411791634 = iter 53 174706124705 := by
  decide +kernel
/-- Cell 13 at j = 4113: u = 3235 + 4113*16384 = 67390627, B = 38817001234, arrivals 186/167. -/
theorem cell13_arrivals :
    iter 186 38817001234 = 1 ∧ iter 167 349353011105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38817001234 ↔ P 349353011105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38817001234 ≠ iter k 349353011105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4113: u = 11427 + 4113*32768 = 134786211, B = 77636857618, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 77636857618 = 1 ∧ iter 182 698731718561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77636857618 ↔ P 698731718561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 142, value 8471. -/
theorem cell14_meet : iter 142 77636857618 = iter 142 698731718561 := by
  decide +kernel
/-- Cell 16 at j = 4113: u = 27811 + 4113*131072 = 539126947, B = 310537121554, arrivals 170/200. -/
theorem cell16_arrivals :
    iter 170 310537121554 = 1 ∧ iter 200 2794834093985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310537121554 ↔ P 2794834093985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 310537121554 = iter 199 2794834093985 := by
  decide +kernel
/-- Cell 17 at j = 4113: u = 224419 + 4113*262144 = 1078422691, B = 621171470098, arrivals 133/217. -/
theorem cell17_arrivals :
    iter 133 621171470098 = 1 ∧ iter 217 5590543230881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621171470098 ↔ P 5590543230881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 621171470098 = iter 216 5590543230881 := by
  decide +kernel
/-- Cell 18 at j = 4113: u = 93347 + 4113*524288 = 2156489891, B = 1242138177298, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1242138177298 = 1 ∧ iter 210 11179243595681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1242138177298 ↔ P 11179243595681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 47. -/
theorem cell18_meet : iter 144 1242138177298 = iter 144 11179243595681 := by
  decide +kernel
/-- Cell 28 at j = 4113: u = 409824419 + 4113*452984832 = 1863536438435, B = 1073396988538642, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 1073396988538642 = 1 ∧ iter 158 9660572896847777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073396988538642 ↔ P 9660572896847777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 94554704036. -/
theorem cell28_meet : iter 42 1073396988538642 = iter 42 9660572896847777 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4113: [0, 2, 3, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4738258 ≠ iter k 42644321 ∧
    iter k 18956818 ≠ iter k 170611361 ∧
    iter k 37911826 ≠ iter k 341206433 ∧
    iter k 303300370 ≠ iter k 2729703329 ∧
    iter k 38817001234 ≠ iter k 349353011105 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4113
