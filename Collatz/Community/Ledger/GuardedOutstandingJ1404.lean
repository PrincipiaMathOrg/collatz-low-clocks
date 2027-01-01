set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1404.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1404, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1404 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1404.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1404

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










/-- Cell 0 at j = 1404: u = 0 + 1404*2 = 2808, B = 1617490, arrivals 135/78. -/
theorem cell0_arrivals :
    iter 135 1617490 = 1 ∧ iter 78 14557409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1617490 ↔ P 14557409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1617490 ≠ iter k 14557409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1404: u = 1 + 1404*4 = 5617, B = 3235474, arrivals 155/136. -/
theorem cell1_arrivals :
    iter 155 3235474 = 1 ∧ iter 136 29119265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3235474 ↔ P 29119265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3235474 ≠ iter k 29119265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1404: u = 7 + 1404*8 = 11239, B = 6473746, arrivals 175/110. -/
theorem cell2_arrivals :
    iter 175 6473746 = 1 ∧ iter 110 58263713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6473746 ↔ P 58263713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6473746 ≠ iter k 58263713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1404: u = 11 + 1404*16 = 22475, B = 12945682, arrivals 84/176. -/
theorem cell3_arrivals :
    iter 84 12945682 = 1 ∧ iter 176 116511137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12945682 ↔ P 116511137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 12945682 = iter 175 116511137 := by
  decide +kernel
/-- Cell 4 at j = 1404: u = 19 + 1404*32 = 44947, B = 25889554, arrivals 134/204. -/
theorem cell4_arrivals :
    iter 134 25889554 = 1 ∧ iter 204 233005985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25889554 ↔ P 233005985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 203, value 2. -/
theorem cell4_meet : iter 203 25889554 = iter 203 233005985 := by
  decide +kernel
/-- Cell 5 at j = 1404: u = 3 + 1404*64 = 89859, B = 51758866, arrivals 140/121. -/
theorem cell5_arrivals :
    iter 140 51758866 = 1 ∧ iter 121 465829793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51758866 ↔ P 465829793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 51758866 ≠ iter k 465829793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1404: u = 99 + 1404*128 = 179811, B = 103571218, arrivals 136/84. -/
theorem cell6_arrivals :
    iter 136 103571218 = 1 ∧ iter 84 932140961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103571218 ↔ P 932140961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 103571218 = iter 135 932140961 := by
  decide +kernel
/-- Cell 7 at j = 1404: u = 35 + 1404*256 = 359459, B = 207048466, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 207048466 = 1 ∧ iter 123 1863436193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207048466 ↔ P 1863436193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20728226. -/
theorem cell7_meet : iter 16 207048466 = iter 16 1863436193 := by
  decide +kernel
/-- Cell 8 at j = 1404: u = 419 + 1404*512 = 719267, B = 414297874, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 414297874 = 1 ∧ iter 89 3728680865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414297874 ↔ P 3728680865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 3280862. -/
theorem cell8_meet : iter 26 414297874 = iter 26 3728680865 := by
  decide +kernel
/-- Cell 9 at j = 1404: u = 675 + 1404*1024 = 1438371, B = 828501778, arrivals 144/139. -/
theorem cell9_arrivals :
    iter 144 828501778 = 1 ∧ iter 139 7456516001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828501778 ↔ P 7456516001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 828501778 ≠ iter k 7456516001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1404: u = 163 + 1404*2048 = 2875555, B = 1656319762, arrivals 145/202. -/
theorem cell10_arrivals :
    iter 145 1656319762 = 1 ∧ iter 202 14906877857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1656319762 ↔ P 14906877857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1656319762 ≠ iter k 14906877857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1404: u = 1187 + 1404*4096 = 5751971, B = 3313135378, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3313135378 = 1 ∧ iter 146 29818218401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3313135378 ↔ P 29818218401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 39355517. -/
theorem cell11_meet : iter 27 3313135378 = iter 27 29818218401 := by
  decide +kernel
/-- Cell 12 at j = 1404: u = 7331 + 1404*8192 = 11508899, B = 6629125906, arrivals 120/204. -/
theorem cell12_arrivals :
    iter 120 6629125906 = 1 ∧ iter 204 59662133153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6629125906 ↔ P 59662133153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6629125906 = iter 203 59662133153 := by
  decide +kernel
/-- Cell 13 at j = 1404: u = 3235 + 1404*16384 = 23006371, B = 13251669778, arrivals 224/213. -/
theorem cell13_arrivals :
    iter 224 13251669778 = 1 ∧ iter 213 119265028001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13251669778 ↔ P 119265028001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13251669778 ≠ iter k 119265028001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1404: u = 11427 + 1404*32768 = 46017699, B = 26506194706, arrivals 244/214. -/
theorem cell14_arrivals :
    iter 244 26506194706 = 1 ∧ iter 214 238555752353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26506194706 ↔ P 238555752353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 26506194706 = iter 243 238555752353 := by
  decide +kernel
/-- Cell 16 at j = 1404: u = 27811 + 1404*131072 = 184052899, B = 106014469906, arrivals 197/227. -/
theorem cell16_arrivals :
    iter 197 106014469906 = 1 ∧ iter 227 954130229153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106014469906 ↔ P 954130229153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 106014469906 = iter 226 954130229153 := by
  decide +kernel
/-- Cell 17 at j = 1404: u = 224419 + 1404*262144 = 368274595, B = 212126166802, arrivals 255/209. -/
theorem cell17_arrivals :
    iter 255 212126166802 = 1 ∧ iter 209 1909135501217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212126166802 ↔ P 1909135501217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 212126166802 = iter 254 1909135501217 := by
  decide +kernel
/-- Cell 18 at j = 1404: u = 93347 + 1404*524288 = 736193699, B = 424047570706, arrivals 153/99. -/
theorem cell18_arrivals :
    iter 153 424047570706 = 1 ∧ iter 99 3816428136353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424047570706 ↔ P 3816428136353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 152, value 2. -/
theorem cell18_meet : iter 152 424047570706 = iter 152 3816428136353 := by
  decide +kernel
/-- Cell 28 at j = 1404: u = 409824419 + 1404*452984832 = 636400528547, B = 366566704443154, arrivals 215/261. -/
theorem cell28_arrivals :
    iter 215 366566704443154 = 1 ∧ iter 261 3299100339988385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366566704443154 ↔ P 3299100339988385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 366566704443154 = iter 260 3299100339988385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1404: [0, 1, 2, 5, 9, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1617490 ≠ iter k 14557409 ∧
    iter k 3235474 ≠ iter k 29119265 ∧
    iter k 6473746 ≠ iter k 58263713 ∧
    iter k 51758866 ≠ iter k 465829793 ∧
    iter k 828501778 ≠ iter k 7456516001 ∧
    iter k 1656319762 ≠ iter k 14906877857 ∧
    iter k 13251669778 ≠ iter k 119265028001 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1404
