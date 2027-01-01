set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3140.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3140, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3140 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3140.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3140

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










/-- Cell 0 at j = 3140: u = 0 + 3140*2 = 6280, B = 3617362, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 3617362 = 1 ∧ iter 133 32556257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3617362 ↔ P 32556257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 38. -/
theorem cell0_meet : iter 118 3617362 = iter 118 32556257 := by
  decide +kernel
/-- Cell 1 at j = 3140: u = 1 + 3140*4 = 12561, B = 7235218, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7235218 = 1 ∧ iter 115 65116961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7235218 ↔ P 65116961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 8606. -/
theorem cell1_meet : iter 43 7235218 = iter 43 65116961 := by
  decide +kernel
/-- Cell 2 at j = 3140: u = 7 + 3140*8 = 25127, B = 14473234, arrivals 173/154. -/
theorem cell2_arrivals :
    iter 173 14473234 = 1 ∧ iter 154 130259105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14473234 ↔ P 130259105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14473234 ≠ iter k 130259105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3140: u = 11 + 3140*16 = 50251, B = 28944658, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 28944658 = 1 ∧ iter 98 260501921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28944658 ↔ P 260501921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 50186000. -/
theorem cell3_meet : iter 42 28944658 = iter 42 260501921 := by
  decide +kernel
/-- Cell 4 at j = 3140: u = 19 + 3140*32 = 100499, B = 57887506, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 57887506 = 1 ∧ iter 118 520987553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57887506 ↔ P 520987553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 8606. -/
theorem cell4_meet : iter 46 57887506 = iter 46 520987553 := by
  decide +kernel
/-- Cell 5 at j = 3140: u = 3 + 3140*64 = 200963, B = 115754770, arrivals 100/157. -/
theorem cell5_arrivals :
    iter 100 115754770 = 1 ∧ iter 157 1041792929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115754770 ↔ P 1041792929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115754770 ≠ iter k 1041792929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3140: u = 99 + 3140*128 = 402019, B = 231563026, arrivals 101/74. -/
theorem cell6_arrivals :
    iter 101 231563026 = 1 ∧ iter 74 2084067233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231563026 ↔ P 2084067233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 231563026 ≠ iter k 2084067233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3140: u = 35 + 3140*256 = 803875, B = 463032082, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 463032082 = 1 ∧ iter 102 4167288737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463032082 ↔ P 4167288737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46355492. -/
theorem cell7_meet : iter 16 463032082 = iter 16 4167288737 := by
  decide +kernel
/-- Cell 8 at j = 3140: u = 419 + 3140*512 = 1608099, B = 926265106, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 926265106 = 1 ∧ iter 179 8336385953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926265106 ↔ P 8336385953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 11002763. -/
theorem cell8_meet : iter 27 926265106 = iter 27 8336385953 := by
  decide +kernel
/-- Cell 9 at j = 3140: u = 675 + 3140*1024 = 3216035, B = 1852436242, arrivals 180/226. -/
theorem cell9_arrivals :
    iter 180 1852436242 = 1 ∧ iter 226 16671926177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1852436242 ↔ P 16671926177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 1852436242 = iter 225 16671926177 := by
  decide +kernel
/-- Cell 10 at j = 3140: u = 163 + 3140*2048 = 6430883, B = 3704188690, arrivals 162/143. -/
theorem cell10_arrivals :
    iter 162 3704188690 = 1 ∧ iter 143 33337698209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3704188690 ↔ P 33337698209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3704188690 ≠ iter k 33337698209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3140: u = 1187 + 3140*4096 = 12862627, B = 7408873234, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7408873234 = 1 ∧ iter 155 66679859105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7408873234 ↔ P 66679859105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 176014559. -/
theorem cell11_meet : iter 26 7408873234 = iter 26 66679859105 := by
  decide +kernel
/-- Cell 12 at j = 3140: u = 7331 + 3140*8192 = 25730211, B = 14820601618, arrivals 107/183. -/
theorem cell12_arrivals :
    iter 107 14820601618 = 1 ∧ iter 183 133385414561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14820601618 ↔ P 133385414561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 14820601618 = iter 182 133385414561 := by
  decide +kernel
/-- Cell 13 at j = 3140: u = 3235 + 3140*16384 = 51448995, B = 29634621202, arrivals 203/146. -/
theorem cell13_arrivals :
    iter 203 29634621202 = 1 ∧ iter 146 266711590817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29634621202 ↔ P 266711590817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29634621202 ≠ iter k 266711590817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3140: u = 11427 + 3140*32768 = 102902947, B = 59272097554, arrivals 174/204. -/
theorem cell14_arrivals :
    iter 174 59272097554 = 1 ∧ iter 204 533448877985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59272097554 ↔ P 533448877985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 59272097554 = iter 203 533448877985 := by
  decide +kernel
/-- Cell 16 at j = 3140: u = 27811 + 3140*131072 = 411593891, B = 237078081298, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 237078081298 = 1 ∧ iter 160 2133702731681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237078081298 ↔ P 2133702731681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 105725369. -/
theorem cell16_meet : iter 46 237078081298 = iter 46 2133702731681 := by
  decide +kernel
/-- Cell 17 at j = 3140: u = 224419 + 3140*262144 = 823356579, B = 474253389586, arrivals 150/177. -/
theorem cell17_arrivals :
    iter 150 474253389586 = 1 ∧ iter 177 4268280506273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474253389586 ↔ P 4268280506273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 474253389586 ≠ iter k 4268280506273 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3140: u = 93347 + 3140*524288 = 1646357667, B = 948302016274, arrivals 181/178. -/
theorem cell18_arrivals :
    iter 181 948302016274 = 1 ∧ iter 178 8534718146465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948302016274 ↔ P 8534718146465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 948302016274 ≠ iter k 8534718146465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3140: u = 409824419 + 3140*452984832 = 1422782196899, B = 819522545413906, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 819522545413906 = 1 ∧ iter 240 7375702908725153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819522545413906 ↔ P 7375702908725153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 312570245495. -/
theorem cell28_meet : iter 70 819522545413906 = iter 70 7375702908725153 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3140: [2, 5, 6, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14473234 ≠ iter k 130259105 ∧
    iter k 115754770 ≠ iter k 1041792929 ∧
    iter k 231563026 ≠ iter k 2084067233 ∧
    iter k 3704188690 ≠ iter k 33337698209 ∧
    iter k 29634621202 ≠ iter k 266711590817 ∧
    iter k 474253389586 ≠ iter k 4268280506273 ∧
    iter k 948302016274 ≠ iter k 8534718146465 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3140
