set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 696.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 696, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 696 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 696.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ696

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










/-- Cell 0 at j = 696: u = 0 + 696*2 = 1392, B = 801874, arrivals 153/153. -/
theorem cell0_arrivals :
    iter 153 801874 = 1 ∧ iter 153 7216865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801874 ↔ P 7216865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 61031. -/
theorem cell0_meet : iter 37 801874 = iter 37 7216865 := by
  decide +kernel
/-- Cell 1 at j = 696: u = 1 + 696*4 = 2785, B = 1604242, arrivals 81/154. -/
theorem cell1_arrivals :
    iter 81 1604242 = 1 ∧ iter 154 14438177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1604242 ↔ P 14438177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1604242 ≠ iter k 14438177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 696: u = 7 + 696*8 = 5575, B = 3211282, arrivals 66/163. -/
theorem cell2_arrivals :
    iter 66 3211282 = 1 ∧ iter 163 28901537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3211282 ↔ P 28901537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3211282 ≠ iter k 28901537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 696: u = 11 + 696*16 = 11147, B = 6420754, arrivals 72/183. -/
theorem cell3_arrivals :
    iter 72 6420754 = 1 ∧ iter 183 57786785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6420754 ↔ P 57786785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6420754 ≠ iter k 57786785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 696: u = 19 + 696*32 = 22291, B = 12839698, arrivals 195/195. -/
theorem cell4_arrivals :
    iter 195 12839698 = 1 ∧ iter 195 115557281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12839698 ↔ P 115557281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 686333. -/
theorem cell4_meet : iter 28 12839698 = iter 28 115557281 := by
  decide +kernel
/-- Cell 5 at j = 696: u = 3 + 696*64 = 44547, B = 25659154, arrivals 196/158. -/
theorem cell5_arrivals :
    iter 196 25659154 = 1 ∧ iter 158 230932385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25659154 ↔ P 230932385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 25659154 = iter 195 230932385 := by
  decide +kernel
/-- Cell 6 at j = 696: u = 99 + 696*128 = 89187, B = 51371794, arrivals 243/243. -/
theorem cell6_arrivals :
    iter 243 51371794 = 1 ∧ iter 243 462346145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51371794 ↔ P 462346145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 3475433. -/
theorem cell6_meet : iter 34 51371794 = iter 34 462346145 := by
  decide +kernel
/-- Cell 7 at j = 696: u = 35 + 696*256 = 178211, B = 102649618, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 102649618 = 1 ∧ iter 106 923846561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102649618 ↔ P 923846561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10276553. -/
theorem cell7_meet : iter 16 102649618 = iter 16 923846561 := by
  decide +kernel
/-- Cell 8 at j = 696: u = 419 + 696*512 = 356771, B = 205500178, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 205500178 = 1 ∧ iter 169 1849501601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205500178 ↔ P 1849501601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 15429917. -/
theorem cell8_meet : iter 18 205500178 = iter 18 1849501601 := by
  decide +kernel
/-- Cell 9 at j = 696: u = 675 + 696*1024 = 713379, B = 410906386, arrivals 59/181. -/
theorem cell9_arrivals :
    iter 59 410906386 = 1 ∧ iter 181 3698157473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410906386 ↔ P 3698157473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 410906386 = iter 180 3698157473 := by
  decide +kernel
/-- Cell 10 at j = 696: u = 163 + 696*2048 = 1425571, B = 821128978, arrivals 125/144. -/
theorem cell10_arrivals :
    iter 125 821128978 = 1 ∧ iter 144 7390160801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821128978 ↔ P 7390160801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 821128978 ≠ iter k 7390160801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 696: u = 1187 + 696*4096 = 2852003, B = 1642753810, arrivals 164/99. -/
theorem cell11_arrivals :
    iter 164 1642753810 = 1 ∧ iter 99 14784784289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1642753810 ↔ P 14784784289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1642753810 ≠ iter k 14784784289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 696: u = 7331 + 696*8192 = 5708963, B = 3288362770, arrivals 249/173. -/
theorem cell12_arrivals :
    iter 249 3288362770 = 1 ∧ iter 173 29595264929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3288362770 ↔ P 29595264929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 248, value 2. -/
theorem cell12_meet : iter 248 3288362770 = iter 248 29595264929 := by
  decide +kernel
/-- Cell 13 at j = 696: u = 3235 + 696*16384 = 11406499, B = 6570143506, arrivals 112/193. -/
theorem cell13_arrivals :
    iter 112 6570143506 = 1 ∧ iter 193 59131291553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6570143506 ↔ P 59131291553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6570143506 ≠ iter k 59131291553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 696: u = 11427 + 696*32768 = 22817955, B = 13143142162, arrivals 213/129. -/
theorem cell14_arrivals :
    iter 213 13143142162 = 1 ∧ iter 129 118288279457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13143142162 ↔ P 118288279457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 13143142162 = iter 212 118288279457 := by
  decide +kernel
/-- Cell 16 at j = 696: u = 27811 + 696*131072 = 91253923, B = 52562259730, arrivals 131/177. -/
theorem cell16_arrivals :
    iter 131 52562259730 = 1 ∧ iter 177 473060337569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52562259730 ↔ P 473060337569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 176, value 2. -/
theorem cell16_meet : iter 176 52562259730 = iter 176 473060337569 := by
  decide +kernel
/-- Cell 17 at j = 696: u = 224419 + 696*262144 = 182676643, B = 105221746450, arrivals 178/170. -/
theorem cell17_arrivals :
    iter 178 105221746450 = 1 ∧ iter 170 946995718049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105221746450 ↔ P 946995718049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 105221746450 = iter 177 946995718049 := by
  decide +kernel
/-- Cell 18 at j = 696: u = 93347 + 696*524288 = 364997795, B = 210238730002, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 210238730002 = 1 ∧ iter 171 1892148570017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210238730002 ↔ P 1892148570017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 47. -/
theorem cell18_meet : iter 105 210238730002 = iter 105 1892148570017 := by
  decide +kernel
/-- Cell 28 at j = 696: u = 409824419 + 696*452984832 = 315687267491, B = 181835866074898, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 181835866074898 = 1 ∧ iter 203 1636522794674081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181835866074898 ↔ P 1636522794674081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 136, value 193520. -/
theorem cell28_meet : iter 136 181835866074898 = iter 136 1636522794674081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 696: [1, 2, 3, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1604242 ≠ iter k 14438177 ∧
    iter k 3211282 ≠ iter k 28901537 ∧
    iter k 6420754 ≠ iter k 57786785 ∧
    iter k 821128978 ≠ iter k 7390160801 ∧
    iter k 1642753810 ≠ iter k 14784784289 ∧
    iter k 6570143506 ≠ iter k 59131291553 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ696
