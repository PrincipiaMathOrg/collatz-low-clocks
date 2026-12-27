set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3040.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3040, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3040 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3040.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3040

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










/-- Cell 0 at j = 3040: u = 0 + 3040*2 = 6080, B = 3502162, arrivals 125/133. -/
theorem cell0_arrivals :
    iter 125 3502162 = 1 ∧ iter 133 31519457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3502162 ↔ P 31519457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3502162 = iter 132 31519457 := by
  decide +kernel
/-- Cell 1 at j = 3040: u = 1 + 3040*4 = 12161, B = 7004818, arrivals 172/126. -/
theorem cell1_arrivals :
    iter 172 7004818 = 1 ∧ iter 126 63043361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7004818 ↔ P 63043361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7004818 = iter 171 63043361 := by
  decide +kernel
/-- Cell 2 at j = 3040: u = 7 + 3040*8 = 24327, B = 14012434, arrivals 146/135. -/
theorem cell2_arrivals :
    iter 146 14012434 = 1 ∧ iter 135 126111905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14012434 ↔ P 126111905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14012434 ≠ iter k 126111905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3040: u = 11 + 3040*16 = 48651, B = 28023058, arrivals 177/188. -/
theorem cell3_arrivals :
    iter 177 28023058 = 1 ∧ iter 188 252207521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28023058 ↔ P 252207521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28023058 ≠ iter k 252207521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3040: u = 19 + 3040*32 = 97299, B = 56044306, arrivals 186/121. -/
theorem cell4_arrivals :
    iter 186 56044306 = 1 ∧ iter 121 504398753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56044306 ↔ P 504398753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56044306 ≠ iter k 504398753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3040: u = 3 + 3040*64 = 194563, B = 112068370, arrivals 157/130. -/
theorem cell5_arrivals :
    iter 157 112068370 = 1 ∧ iter 130 1008615329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112068370 ↔ P 1008615329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112068370 ≠ iter k 1008615329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3040: u = 99 + 3040*128 = 389219, B = 224190226, arrivals 150/177. -/
theorem cell6_arrivals :
    iter 150 224190226 = 1 ∧ iter 177 2017712033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224190226 ↔ P 2017712033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 224190226 ≠ iter k 2017712033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3040: u = 35 + 3040*256 = 778275, B = 448286482, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 448286482 = 1 ∧ iter 170 4034578337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448286482 ↔ P 4034578337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44879267. -/
theorem cell7_meet : iter 16 448286482 = iter 16 4034578337 := by
  decide +kernel
/-- Cell 8 at j = 3040: u = 419 + 3040*512 = 1556899, B = 896773906, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 896773906 = 1 ∧ iter 133 8070965153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896773906 ↔ P 8070965153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 67333988. -/
theorem cell8_meet : iter 18 896773906 = iter 18 8070965153 := by
  decide +kernel
/-- Cell 9 at j = 3040: u = 675 + 3040*1024 = 3113635, B = 1793453842, arrivals 142/194. -/
theorem cell9_arrivals :
    iter 142 1793453842 = 1 ∧ iter 194 16141084577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1793453842 ↔ P 16141084577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1793453842 = iter 193 16141084577 := by
  decide +kernel
/-- Cell 10 at j = 3040: u = 163 + 3040*2048 = 6226083, B = 3586223890, arrivals 135/219. -/
theorem cell10_arrivals :
    iter 135 3586223890 = 1 ∧ iter 219 32276015009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3586223890 ↔ P 32276015009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3586223890 = iter 218 32276015009 := by
  decide +kernel
/-- Cell 11 at j = 3040: u = 1187 + 3040*4096 = 12453027, B = 7172943634, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 7172943634 = 1 ∧ iter 112 64556492705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7172943634 ↔ P 64556492705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 15975893. -/
theorem cell11_meet : iter 31 7172943634 = iter 31 64556492705 := by
  decide +kernel
/-- Cell 12 at j = 3040: u = 7331 + 3040*8192 = 24911011, B = 14348742418, arrivals 113/213. -/
theorem cell12_arrivals :
    iter 113 14348742418 = 1 ∧ iter 213 129138681761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14348742418 ↔ P 129138681761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 14348742418 = iter 212 129138681761 := by
  decide +kernel
/-- Cell 13 at j = 3040: u = 3235 + 3040*16384 = 49810595, B = 28690902802, arrivals 114/157. -/
theorem cell13_arrivals :
    iter 114 28690902802 = 1 ∧ iter 157 258218125217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28690902802 ↔ P 258218125217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28690902802 ≠ iter k 258218125217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3040: u = 11427 + 3040*32768 = 99626147, B = 57384660754, arrivals 353/147. -/
theorem cell14_arrivals :
    iter 353 57384660754 = 1 ∧ iter 147 516461946785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57384660754 ↔ P 516461946785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 352, value 2. -/
theorem cell14_meet : iter 352 57384660754 = iter 352 516461946785 := by
  decide +kernel
/-- Cell 16 at j = 3040: u = 27811 + 3040*131072 = 398486691, B = 229528334098, arrivals 122/117. -/
theorem cell16_arrivals :
    iter 122 229528334098 = 1 ∧ iter 117 2065755006881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229528334098 ↔ P 2065755006881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 229528334098 ≠ iter k 2065755006881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3040: u = 224419 + 3040*262144 = 797142179, B = 459153895186, arrivals 142/180. -/
theorem cell17_arrivals :
    iter 142 459153895186 = 1 ∧ iter 180 4132385056673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459153895186 ↔ P 4132385056673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 459153895186 = iter 179 4132385056673 := by
  decide +kernel
/-- Cell 18 at j = 3040: u = 93347 + 3040*524288 = 1593928867, B = 918103027474, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 918103027474 = 1 ∧ iter 124 8262927247265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918103027474 ↔ P 8262927247265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 431333228. -/
theorem cell18_meet : iter 38 918103027474 = iter 38 8262927247265 := by
  decide +kernel
/-- Cell 28 at j = 3040: u = 409824419 + 3040*452984832 = 1377483713699, B = 793430619090706, arrivals 167/175. -/
theorem cell28_arrivals :
    iter 167 793430619090706 = 1 ∧ iter 175 7140875571816353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793430619090706 ↔ P 7140875571816353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2. -/
theorem cell28_meet : iter 174 793430619090706 = iter 174 7140875571816353 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3040: [2, 3, 4, 5, 6, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14012434 ≠ iter k 126111905 ∧
    iter k 28023058 ≠ iter k 252207521 ∧
    iter k 56044306 ≠ iter k 504398753 ∧
    iter k 112068370 ≠ iter k 1008615329 ∧
    iter k 224190226 ≠ iter k 2017712033 ∧
    iter k 28690902802 ≠ iter k 258218125217 ∧
    iter k 229528334098 ≠ iter k 2065755006881 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3040
