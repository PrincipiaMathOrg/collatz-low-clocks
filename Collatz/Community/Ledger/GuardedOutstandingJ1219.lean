set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1219.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1219, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1219 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1219.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1219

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










/-- Cell 0 at j = 1219: u = 0 + 1219*2 = 2438, B = 1404370, arrivals 111/176. -/
theorem cell0_arrivals :
    iter 111 1404370 = 1 ∧ iter 176 12639329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1404370 ↔ P 12639329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1404370 ≠ iter k 12639329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1219: u = 1 + 1219*4 = 4877, B = 2809234, arrivals 177/88. -/
theorem cell1_arrivals :
    iter 177 2809234 = 1 ∧ iter 88 25283105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2809234 ↔ P 25283105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2809234 ≠ iter k 25283105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1219: u = 7 + 1219*8 = 9759, B = 5621266, arrivals 75/89. -/
theorem cell2_arrivals :
    iter 75 5621266 = 1 ∧ iter 89 50591393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5621266 ↔ P 50591393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 2. -/
theorem cell2_meet : iter 88 5621266 = iter 88 50591393 := by
  decide +kernel
/-- Cell 3 at j = 1219: u = 11 + 1219*16 = 19515, B = 11240722, arrivals 95/152. -/
theorem cell3_arrivals :
    iter 95 11240722 = 1 ∧ iter 152 101166497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11240722 ↔ P 101166497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11240722 ≠ iter k 101166497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1219: u = 19 + 1219*32 = 39027, B = 22479634, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 22479634 = 1 ∧ iter 96 202316705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22479634 ↔ P 202316705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 570302. -/
theorem cell4_meet : iter 37 22479634 = iter 37 202316705 := by
  decide +kernel
/-- Cell 5 at j = 1219: u = 3 + 1219*64 = 78019, B = 44939026, arrivals 124/200. -/
theorem cell5_arrivals :
    iter 124 44939026 = 1 ∧ iter 200 404451233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44939026 ↔ P 404451233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 44939026 = iter 199 404451233 := by
  decide +kernel
/-- Cell 6 at j = 1219: u = 99 + 1219*128 = 156131, B = 89931538, arrivals 220/155. -/
theorem cell6_arrivals :
    iter 220 89931538 = 1 ∧ iter 155 809383841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89931538 ↔ P 809383841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 89931538 ≠ iter k 809383841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1219: u = 35 + 1219*256 = 312099, B = 179769106, arrivals 183/129. -/
theorem cell7_arrivals :
    iter 183 179769106 = 1 ∧ iter 129 1617921953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179769106 ↔ P 1617921953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 179769106 = iter 182 1617921953 := by
  decide +kernel
/-- Cell 8 at j = 1219: u = 419 + 1219*512 = 624547, B = 359739154, arrivals 119/146. -/
theorem cell8_arrivals :
    iter 119 359739154 = 1 ∧ iter 146 3237652385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359739154 ↔ P 3237652385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 359739154 ≠ iter k 3237652385 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1219: u = 675 + 1219*1024 = 1248931, B = 719384338, arrivals 158/112. -/
theorem cell9_arrivals :
    iter 158 719384338 = 1 ∧ iter 112 6474459041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719384338 ↔ P 6474459041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 719384338 = iter 157 6474459041 := by
  decide +kernel
/-- Cell 10 at j = 1219: u = 163 + 1219*2048 = 2496675, B = 1438084882, arrivals 186/186. -/
theorem cell10_arrivals :
    iter 186 1438084882 = 1 ∧ iter 186 12942763937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1438084882 ↔ P 12942763937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 85, value 4070. -/
theorem cell10_meet : iter 85 1438084882 = iter 85 12942763937 := by
  decide +kernel
/-- Cell 11 at j = 1219: u = 1187 + 1219*4096 = 4994211, B = 2876665618, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 2876665618 = 1 ∧ iter 187 25889990561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2876665618 ↔ P 25889990561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 47. -/
theorem cell11_meet : iter 121 2876665618 = iter 121 25889990561 := by
  decide +kernel
/-- Cell 12 at j = 1219: u = 7331 + 1219*8192 = 9993379, B = 5756186386, arrivals 115/337. -/
theorem cell12_arrivals :
    iter 115 5756186386 = 1 ∧ iter 337 51805677473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5756186386 ↔ P 51805677473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 336, value 2. -/
theorem cell12_meet : iter 336 5756186386 = iter 336 51805677473 := by
  decide +kernel
/-- Cell 13 at j = 1219: u = 3235 + 1219*16384 = 19975331, B = 11505790738, arrivals 100/184. -/
theorem cell13_arrivals :
    iter 100 11505790738 = 1 ∧ iter 184 103552116641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11505790738 ↔ P 103552116641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 11505790738 = iter 183 103552116641 := by
  decide +kernel
/-- Cell 14 at j = 1219: u = 11427 + 1219*32768 = 39955619, B = 23014436626, arrivals 117/190. -/
theorem cell14_arrivals :
    iter 117 23014436626 = 1 ∧ iter 190 207129929633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23014436626 ↔ P 207129929633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23014436626 ≠ iter k 207129929633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1219: u = 27811 + 1219*131072 = 159804579, B = 92047437586, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 92047437586 = 1 ∧ iter 173 828426938273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92047437586 ↔ P 828426938273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 43244732. -/
theorem cell16_meet : iter 38 92047437586 = iter 38 828426938273 := by
  decide +kernel
/-- Cell 17 at j = 1219: u = 224419 + 1219*262144 = 319777955, B = 184192102162, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 184192102162 = 1 ∧ iter 158 1657728919457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184192102162 ↔ P 1657728919457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 497. -/
theorem cell17_meet : iter 141 184192102162 = iter 141 1657728919457 := by
  decide +kernel
/-- Cell 18 at j = 1219: u = 93347 + 1219*524288 = 639200419, B = 368179441426, arrivals 194/175. -/
theorem cell18_arrivals :
    iter 194 368179441426 = 1 ∧ iter 175 3313614972833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368179441426 ↔ P 3313614972833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 368179441426 ≠ iter k 3313614972833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1219: u = 409824419 + 1219*452984832 = 552598334627, B = 318296640745234, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 318296640745234 = 1 ∧ iter 164 2864669766707105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318296640745234 ↔ P 2864669766707105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 350877035. -/
theorem cell28_meet : iter 61 318296640745234 = iter 61 2864669766707105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1219: [0, 1, 3, 6, 8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1404370 ≠ iter k 12639329 ∧
    iter k 2809234 ≠ iter k 25283105 ∧
    iter k 11240722 ≠ iter k 101166497 ∧
    iter k 89931538 ≠ iter k 809383841 ∧
    iter k 359739154 ≠ iter k 3237652385 ∧
    iter k 23014436626 ≠ iter k 207129929633 ∧
    iter k 368179441426 ≠ iter k 3313614972833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1219
