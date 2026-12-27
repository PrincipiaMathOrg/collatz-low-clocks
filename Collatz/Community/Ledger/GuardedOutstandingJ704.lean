set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 704.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 704, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 704 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 704.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ704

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










/-- Cell 0 at j = 704: u = 0 + 704*2 = 1408, B = 811090, arrivals 61/115. -/
theorem cell0_arrivals :
    iter 61 811090 = 1 ∧ iter 115 7299809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811090 ↔ P 7299809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 811090 = iter 114 7299809 := by
  decide +kernel
/-- Cell 1 at j = 704: u = 1 + 704*4 = 2817, B = 1622674, arrivals 62/97. -/
theorem cell1_arrivals :
    iter 62 1622674 = 1 ∧ iter 97 14604065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1622674 ↔ P 14604065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1622674 ≠ iter k 14604065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 704: u = 7 + 704*8 = 5639, B = 3248146, arrivals 52/136. -/
theorem cell2_arrivals :
    iter 52 3248146 = 1 ∧ iter 136 29233313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3248146 ↔ P 29233313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 3248146 = iter 135 29233313 := by
  decide +kernel
/-- Cell 3 at j = 704: u = 11 + 704*16 = 11275, B = 6494482, arrivals 118/83. -/
theorem cell3_arrivals :
    iter 118 6494482 = 1 ∧ iter 83 58450337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6494482 ↔ P 58450337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6494482 ≠ iter k 58450337 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 704: u = 19 + 704*32 = 22547, B = 12987154, arrivals 65/119. -/
theorem cell4_arrivals :
    iter 65 12987154 = 1 ∧ iter 119 116884385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12987154 ↔ P 116884385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 12987154 = iter 118 116884385 := by
  decide +kernel
/-- Cell 5 at j = 704: u = 3 + 704*64 = 45059, B = 25954066, arrivals 66/66. -/
theorem cell5_arrivals :
    iter 66 25954066 = 1 ∧ iter 66 233586593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25954066 ↔ P 233586593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 2923130. -/
theorem cell5_meet : iter 19 25954066 = iter 19 233586593 := by
  decide +kernel
/-- Cell 6 at j = 704: u = 99 + 704*128 = 90211, B = 51961618, arrivals 140/159. -/
theorem cell6_arrivals :
    iter 140 51961618 = 1 ∧ iter 159 467654561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51961618 ↔ P 467654561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51961618 ≠ iter k 467654561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 704: u = 35 + 704*256 = 180259, B = 103829266, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 103829266 = 1 ∧ iter 179 934463393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103829266 ↔ P 934463393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10394651. -/
theorem cell7_meet : iter 16 103829266 = iter 16 934463393 := by
  decide +kernel
/-- Cell 8 at j = 704: u = 419 + 704*512 = 360867, B = 207859474, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 207859474 = 1 ∧ iter 88 1870735265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207859474 ↔ P 1870735265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 15607064. -/
theorem cell8_meet : iter 18 207859474 = iter 18 1870735265 := by
  decide +kernel
/-- Cell 9 at j = 704: u = 675 + 704*1024 = 721571, B = 415624978, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 415624978 = 1 ∧ iter 143 3740624801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415624978 ↔ P 3740624801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 20. -/
theorem cell9_meet : iter 137 415624978 = iter 137 3740624801 := by
  decide +kernel
/-- Cell 10 at j = 704: u = 163 + 704*2048 = 1441955, B = 830566162, arrivals 87/163. -/
theorem cell10_arrivals :
    iter 87 830566162 = 1 ∧ iter 163 7475095457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830566162 ↔ P 7475095457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 830566162 = iter 162 7475095457 := by
  decide +kernel
/-- Cell 11 at j = 704: u = 1187 + 704*4096 = 2884771, B = 1661628178, arrivals 72/275. -/
theorem cell11_arrivals :
    iter 72 1661628178 = 1 ∧ iter 275 14954653601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1661628178 ↔ P 14954653601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1661628178 ≠ iter k 14954653601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 704: u = 7331 + 704*8192 = 5774499, B = 3326111506, arrivals 138/92. -/
theorem cell12_arrivals :
    iter 138 3326111506 = 1 ∧ iter 92 29935003553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3326111506 ↔ P 29935003553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 3326111506 = iter 137 29935003553 := by
  decide +kernel
/-- Cell 13 at j = 704: u = 3235 + 704*16384 = 11537571, B = 6645640978, arrivals 142/231. -/
theorem cell13_arrivals :
    iter 142 6645640978 = 1 ∧ iter 231 59810768801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6645640978 ↔ P 59810768801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6645640978 ≠ iter k 59810768801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 704: u = 11427 + 704*32768 = 23080099, B = 13294137106, arrivals 167/167. -/
theorem cell14_arrivals :
    iter 167 13294137106 = 1 ∧ iter 167 119647233953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13294137106 ↔ P 119647233953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 1667405. -/
theorem cell14_meet : iter 51 13294137106 = iter 51 119647233953 := by
  decide +kernel
/-- Cell 16 at j = 704: u = 27811 + 704*131072 = 92302499, B = 53166239506, arrivals 131/215. -/
theorem cell16_arrivals :
    iter 131 53166239506 = 1 ∧ iter 215 478496155553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53166239506 ↔ P 478496155553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 53166239506 = iter 214 478496155553 := by
  decide +kernel
/-- Cell 17 at j = 704: u = 224419 + 704*262144 = 184773795, B = 106429706002, arrivals 97/243. -/
theorem cell17_arrivals :
    iter 97 106429706002 = 1 ∧ iter 243 957867354017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106429706002 ↔ P 957867354017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 242, value 2. -/
theorem cell17_meet : iter 242 106429706002 = iter 242 957867354017 := by
  decide +kernel
/-- Cell 18 at j = 704: u = 93347 + 704*524288 = 369192099, B = 212654649106, arrivals 95/217. -/
theorem cell18_arrivals :
    iter 95 212654649106 = 1 ∧ iter 217 1913891841953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212654649106 ↔ P 1913891841953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 212654649106 = iter 216 1913891841953 := by
  decide +kernel
/-- Cell 28 at j = 704: u = 409824419 + 704*452984832 = 319311146147, B = 183923220180754, arrivals 138/138. -/
theorem cell28_arrivals :
    iter 138 183923220180754 = 1 ∧ iter 138 1655308981626785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183923220180754 ↔ P 1655308981626785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 82020868832. -/
theorem cell28_meet : iter 46 183923220180754 = iter 46 1655308981626785 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 704: [1, 3, 6, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1622674 ≠ iter k 14604065 ∧
    iter k 6494482 ≠ iter k 58450337 ∧
    iter k 51961618 ≠ iter k 467654561 ∧
    iter k 1661628178 ≠ iter k 14954653601 ∧
    iter k 6645640978 ≠ iter k 59810768801 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ704
