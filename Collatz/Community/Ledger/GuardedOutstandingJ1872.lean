set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1872.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1872, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1872 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1872.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1872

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










/-- Cell 0 at j = 1872: u = 0 + 1872*2 = 3744, B = 2156626, arrivals 72/137. -/
theorem cell0_arrivals :
    iter 72 2156626 = 1 ∧ iter 137 19409633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2156626 ↔ P 19409633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2156626 ≠ iter k 19409633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1872: u = 1 + 1872*4 = 7489, B = 4313746, arrivals 184/157. -/
theorem cell1_arrivals :
    iter 184 4313746 = 1 ∧ iter 157 38823713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4313746 ↔ P 38823713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4313746 ≠ iter k 38823713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1872: u = 7 + 1872*8 = 14983, B = 8630290, arrivals 139/82. -/
theorem cell2_arrivals :
    iter 139 8630290 = 1 ∧ iter 82 77672609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8630290 ↔ P 77672609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8630290 ≠ iter k 77672609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1872: u = 11 + 1872*16 = 29963, B = 17258770, arrivals 86/135. -/
theorem cell3_arrivals :
    iter 86 17258770 = 1 ∧ iter 135 155328929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17258770 ↔ P 155328929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17258770 ≠ iter k 155328929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1872: u = 19 + 1872*32 = 59923, B = 34515730, arrivals 179/179. -/
theorem cell4_arrivals :
    iter 179 34515730 = 1 ∧ iter 179 310641569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34515730 ↔ P 310641569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 21917. -/
theorem cell4_meet : iter 55 34515730 = iter 55 310641569 := by
  decide +kernel
/-- Cell 5 at j = 1872: u = 3 + 1872*64 = 119811, B = 69011218, arrivals 207/199. -/
theorem cell5_arrivals :
    iter 207 69011218 = 1 ∧ iter 199 621100961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69011218 ↔ P 621100961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 206, value 2. -/
theorem cell5_meet : iter 206 69011218 = iter 206 621100961 := by
  decide +kernel
/-- Cell 6 at j = 1872: u = 99 + 1872*128 = 239715, B = 138075922, arrivals 181/181. -/
theorem cell6_arrivals :
    iter 181 138075922 = 1 ∧ iter 181 1242683297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138075922 ↔ P 1242683297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 11071034. -/
theorem cell6_meet : iter 29 138075922 = iter 29 1242683297 := by
  decide +kernel
/-- Cell 7 at j = 1872: u = 35 + 1872*256 = 479267, B = 276057874, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 276057874 = 1 ∧ iter 163 2484520865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276057874 ↔ P 2484520865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27636959. -/
theorem cell7_meet : iter 16 276057874 = iter 16 2484520865 := by
  decide +kernel
/-- Cell 8 at j = 1872: u = 419 + 1872*512 = 958883, B = 552316690, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 552316690 = 1 ∧ iter 164 4970850209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552316690 ↔ P 4970850209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 41470526. -/
theorem cell8_meet : iter 18 552316690 = iter 18 4970850209 := by
  decide +kernel
/-- Cell 9 at j = 1872: u = 675 + 1872*1024 = 1917603, B = 1104539410, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 1104539410 = 1 ∧ iter 165 9940854689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104539410 ↔ P 9940854689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 99, value 47. -/
theorem cell9_meet : iter 99 1104539410 = iter 99 9940854689 := by
  decide +kernel
/-- Cell 10 at j = 1872: u = 163 + 1872*2048 = 3834019, B = 2208395026, arrivals 128/223. -/
theorem cell10_arrivals :
    iter 128 2208395026 = 1 ∧ iter 223 19875555233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2208395026 ↔ P 19875555233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2208395026 ≠ iter k 19875555233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1872: u = 1187 + 1872*4096 = 7668899, B = 4417285906, arrivals 194/129. -/
theorem cell11_arrivals :
    iter 194 4417285906 = 1 ∧ iter 129 39755573153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4417285906 ↔ P 39755573153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4417285906 ≠ iter k 39755573153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1872: u = 7331 + 1872*8192 = 15342755, B = 8837426962, arrivals 187/217. -/
theorem cell12_arrivals :
    iter 187 8837426962 = 1 ∧ iter 217 79536842657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8837426962 ↔ P 79536842657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 216, value 2. -/
theorem cell12_meet : iter 216 8837426962 = iter 216 79536842657 := by
  decide +kernel
/-- Cell 13 at j = 1872: u = 3235 + 1872*16384 = 30674083, B = 17668271890, arrivals 131/131. -/
theorem cell13_arrivals :
    iter 131 17668271890 = 1 ∧ iter 131 159014447009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17668271890 ↔ P 159014447009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 189100694. -/
theorem cell13_meet : iter 43 17668271890 = iter 43 159014447009 := by
  decide +kernel
/-- Cell 14 at j = 1872: u = 11427 + 1872*32768 = 61353123, B = 35339398930, arrivals 170/208. -/
theorem cell14_arrivals :
    iter 170 35339398930 = 1 ∧ iter 208 318054590369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35339398930 ↔ P 318054590369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 35339398930 = iter 207 318054590369 := by
  decide +kernel
/-- Cell 16 at j = 1872: u = 27811 + 1872*131072 = 245394595, B = 141347286802, arrivals 153/248. -/
theorem cell16_arrivals :
    iter 153 141347286802 = 1 ∧ iter 248 1272125581217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141347286802 ↔ P 1272125581217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 141347286802 ≠ iter k 1272125581217 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1872: u = 224419 + 1872*262144 = 490957987, B = 282791800594, arrivals 192/149. -/
theorem cell17_arrivals :
    iter 192 282791800594 = 1 ∧ iter 149 2545126205345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282791800594 ↔ P 2545126205345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 282791800594 ≠ iter k 2545126205345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1872: u = 93347 + 1872*524288 = 981560483, B = 565378838290, arrivals 166/182. -/
theorem cell18_arrivals :
    iter 166 565378838290 = 1 ∧ iter 182 5088409544609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565378838290 ↔ P 5088409544609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 565378838290 = iter 181 5088409544609 := by
  decide +kernel
/-- Cell 28 at j = 1872: u = 409824419 + 1872*452984832 = 848397429923, B = 488676919635730, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 488676919635730 = 1 ∧ iter 198 4398092276721569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488676919635730 ↔ P 4398092276721569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 653778878276. -/
theorem cell28_meet : iter 46 488676919635730 = iter 46 4398092276721569 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1872: [0, 1, 2, 3, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2156626 ≠ iter k 19409633 ∧
    iter k 4313746 ≠ iter k 38823713 ∧
    iter k 8630290 ≠ iter k 77672609 ∧
    iter k 17258770 ≠ iter k 155328929 ∧
    iter k 2208395026 ≠ iter k 19875555233 ∧
    iter k 4417285906 ≠ iter k 39755573153 ∧
    iter k 141347286802 ≠ iter k 1272125581217 ∧
    iter k 282791800594 ≠ iter k 2545126205345 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1872
