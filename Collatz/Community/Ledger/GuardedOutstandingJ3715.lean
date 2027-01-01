set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3715.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3715, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3715 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3715.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3715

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










/-- Cell 0 at j = 3715: u = 0 + 3715*2 = 7430, B = 4279762, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4279762 = 1 ∧ iter 130 38517857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4279762 ↔ P 38517857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 193025. -/
theorem cell0_meet : iter 33 4279762 = iter 33 38517857 := by
  decide +kernel
/-- Cell 1 at j = 3715: u = 1 + 3715*4 = 14861, B = 8560018, arrivals 85/74. -/
theorem cell1_arrivals :
    iter 85 8560018 = 1 ∧ iter 74 77040161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8560018 ↔ P 77040161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8560018 ≠ iter k 77040161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3715: u = 7 + 3715*8 = 29727, B = 17122834, arrivals 159/243. -/
theorem cell2_arrivals :
    iter 159 17122834 = 1 ∧ iter 243 154105505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17122834 ↔ P 154105505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 242, value 2. -/
theorem cell2_meet : iter 242 17122834 = iter 242 154105505 := by
  decide +kernel
/-- Cell 3 at j = 3715: u = 11 + 3715*16 = 59451, B = 34243858, arrivals 103/122. -/
theorem cell3_arrivals :
    iter 103 34243858 = 1 ∧ iter 122 308194721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34243858 ↔ P 308194721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34243858 ≠ iter k 308194721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3715: u = 19 + 3715*32 = 118899, B = 68485906, arrivals 72/188. -/
theorem cell4_arrivals :
    iter 72 68485906 = 1 ∧ iter 188 616373153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68485906 ↔ P 616373153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 68485906 = iter 187 616373153 := by
  decide +kernel
/-- Cell 5 at j = 3715: u = 3 + 3715*64 = 237763, B = 136951570, arrivals 162/208. -/
theorem cell5_arrivals :
    iter 162 136951570 = 1 ∧ iter 208 1232564129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136951570 ↔ P 1232564129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 136951570 = iter 207 1232564129 := by
  decide +kernel
/-- Cell 6 at j = 3715: u = 99 + 3715*128 = 475619, B = 273956626, arrivals 190/74. -/
theorem cell6_arrivals :
    iter 190 273956626 = 1 ∧ iter 74 2465609633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273956626 ↔ P 2465609633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 273956626 = iter 189 2465609633 := by
  decide +kernel
/-- Cell 7 at j = 3715: u = 35 + 3715*256 = 951075, B = 547819282, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 547819282 = 1 ∧ iter 164 4930373537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547819282 ↔ P 4930373537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 39044063. -/
theorem cell7_meet : iter 26 547819282 = iter 26 4930373537 := by
  decide +kernel
/-- Cell 8 at j = 3715: u = 419 + 3715*512 = 1902499, B = 1095839506, arrivals 81/203. -/
theorem cell8_arrivals :
    iter 81 1095839506 = 1 ∧ iter 203 9862555553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095839506 ↔ P 9862555553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 1095839506 = iter 202 9862555553 := by
  decide +kernel
/-- Cell 9 at j = 3715: u = 675 + 3715*1024 = 3804835, B = 2191585042, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2191585042 = 1 ∧ iter 174 19724265377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2191585042 ↔ P 19724265377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 3909365. -/
theorem cell9_meet : iter 44 2191585042 = iter 44 19724265377 := by
  decide +kernel
/-- Cell 10 at j = 3715: u = 163 + 3715*2048 = 7608483, B = 4382486290, arrivals 186/140. -/
theorem cell10_arrivals :
    iter 186 4382486290 = 1 ∧ iter 140 39442376609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4382486290 ↔ P 39442376609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4382486290 = iter 185 39442376609 := by
  decide +kernel
/-- Cell 11 at j = 3715: u = 1187 + 3715*4096 = 15217827, B = 8765468434, arrivals 168/355. -/
theorem cell11_arrivals :
    iter 168 8765468434 = 1 ∧ iter 355 78889215905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8765468434 ↔ P 78889215905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8765468434 ≠ iter k 78889215905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3715: u = 7331 + 3715*8192 = 30440611, B = 17533792018, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 17533792018 = 1 ∧ iter 131 157804128161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17533792018 ↔ P 157804128161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 29688617. -/
theorem cell12_meet : iter 52 17533792018 = iter 52 157804128161 := by
  decide +kernel
/-- Cell 13 at j = 3715: u = 3235 + 3715*16384 = 60869795, B = 35061002002, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 35061002002 = 1 ∧ iter 178 315549018017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35061002002 ↔ P 315549018017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 263551688. -/
theorem cell13_meet : iter 34 35061002002 = iter 34 315549018017 := by
  decide +kernel
/-- Cell 14 at j = 3715: u = 11427 + 3715*32768 = 121744547, B = 70124859154, arrivals 171/209. -/
theorem cell14_arrivals :
    iter 171 70124859154 = 1 ∧ iter 209 631123732385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70124859154 ↔ P 631123732385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 70124859154 = iter 208 631123732385 := by
  decide +kernel
/-- Cell 16 at j = 3715: u = 27811 + 3715*131072 = 486960291, B = 280489127698, arrivals 135/146. -/
theorem cell16_arrivals :
    iter 135 280489127698 = 1 ∧ iter 146 2524402149281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280489127698 ↔ P 2524402149281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 280489127698 ≠ iter k 2524402149281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3715: u = 224419 + 3715*262144 = 974089379, B = 561075482386, arrivals 182/155. -/
theorem cell17_arrivals :
    iter 182 561075482386 = 1 ∧ iter 155 5049679341473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561075482386 ↔ P 5049679341473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 561075482386 ≠ iter k 5049679341473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3715: u = 93347 + 3715*524288 = 1947823267, B = 1121946201874, arrivals 221/137. -/
theorem cell18_arrivals :
    iter 221 1121946201874 = 1 ∧ iter 137 10097515816865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121946201874 ↔ P 10097515816865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1121946201874 = iter 220 10097515816865 := by
  decide +kernel
/-- Cell 28 at j = 3715: u = 409824419 + 3715*452984832 = 1683248475299, B = 969551121772306, arrivals 161/245. -/
theorem cell28_arrivals :
    iter 161 969551121772306 = 1 ∧ iter 245 8725960095950753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969551121772306 ↔ P 8725960095950753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 969551121772306 = iter 244 8725960095950753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3715: [1, 3, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8560018 ≠ iter k 77040161 ∧
    iter k 34243858 ≠ iter k 308194721 ∧
    iter k 8765468434 ≠ iter k 78889215905 ∧
    iter k 280489127698 ≠ iter k 2524402149281 ∧
    iter k 561075482386 ≠ iter k 5049679341473 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3715
