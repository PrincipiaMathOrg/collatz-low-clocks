set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2116.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2116, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2116 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2116.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2116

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










/-- Cell 0 at j = 2116: u = 0 + 2116*2 = 4232, B = 2437714, arrivals 45/134. -/
theorem cell0_arrivals :
    iter 45 2437714 = 1 ∧ iter 134 21939425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2437714 ↔ P 21939425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2437714 ≠ iter k 21939425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2116: u = 1 + 2116*4 = 8465, B = 4875922, arrivals 78/116. -/
theorem cell1_arrivals :
    iter 78 4875922 = 1 ∧ iter 116 43883297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4875922 ↔ P 43883297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4875922 = iter 115 43883297 := by
  decide +kernel
/-- Cell 2 at j = 2116: u = 7 + 2116*8 = 16935, B = 9754642, arrivals 79/163. -/
theorem cell2_arrivals :
    iter 79 9754642 = 1 ∧ iter 163 87791777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9754642 ↔ P 87791777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 9754642 = iter 162 87791777 := by
  decide +kernel
/-- Cell 3 at j = 2116: u = 11 + 2116*16 = 33867, B = 19507474, arrivals 156/102. -/
theorem cell3_arrivals :
    iter 156 19507474 = 1 ∧ iter 102 175567265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19507474 ↔ P 175567265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 19507474 = iter 155 175567265 := by
  decide +kernel
/-- Cell 4 at j = 2116: u = 19 + 2116*32 = 67731, B = 39013138, arrivals 65/165. -/
theorem cell4_arrivals :
    iter 65 39013138 = 1 ∧ iter 165 351118241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39013138 ↔ P 351118241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 39013138 = iter 164 351118241 := by
  decide +kernel
/-- Cell 5 at j = 2116: u = 3 + 2116*64 = 135427, B = 78006034, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 78006034 = 1 ∧ iter 166 702054305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78006034 ↔ P 702054305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 3827. -/
theorem cell5_meet : iter 111 78006034 = iter 111 702054305 := by
  decide +kernel
/-- Cell 6 at j = 2116: u = 99 + 2116*128 = 270947, B = 156065554, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 156065554 = 1 ∧ iter 178 1404589985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156065554 ↔ P 1404589985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 132131. -/
theorem cell6_meet : iter 53 156065554 = iter 53 1404589985 := by
  decide +kernel
/-- Cell 7 at j = 2116: u = 35 + 2116*256 = 541731, B = 312037138, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 312037138 = 1 ∧ iter 141 2808334241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312037138 ↔ P 2808334241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31238948. -/
theorem cell7_meet : iter 16 312037138 = iter 16 2808334241 := by
  decide +kernel
/-- Cell 8 at j = 2116: u = 419 + 2116*512 = 1083811, B = 624275218, arrivals 153/180. -/
theorem cell8_arrivals :
    iter 153 624275218 = 1 ∧ iter 180 5618476961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624275218 ↔ P 5618476961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 624275218 ≠ iter k 5618476961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2116: u = 675 + 2116*1024 = 2167459, B = 1248456466, arrivals 108/138. -/
theorem cell9_arrivals :
    iter 108 1248456466 = 1 ∧ iter 138 11236108193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248456466 ↔ P 11236108193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1248456466 = iter 137 11236108193 := by
  decide +kernel
/-- Cell 10 at j = 2116: u = 163 + 2116*2048 = 4333731, B = 2496229138, arrivals 106/155. -/
theorem cell10_arrivals :
    iter 106 2496229138 = 1 ∧ iter 155 22466062241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2496229138 ↔ P 22466062241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2496229138 ≠ iter k 22466062241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2116: u = 1187 + 2116*4096 = 8668323, B = 4992954130, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 4992954130 = 1 ∧ iter 172 44936587169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4992954130 ↔ P 44936587169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 118618931. -/
theorem cell11_meet : iter 26 4992954130 = iter 26 44936587169 := by
  decide +kernel
/-- Cell 12 at j = 2116: u = 7331 + 2116*8192 = 17341603, B = 9988763410, arrivals 146/165. -/
theorem cell12_arrivals :
    iter 146 9988763410 = 1 ∧ iter 165 89898870689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9988763410 ↔ P 89898870689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9988763410 ≠ iter k 89898870689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2116: u = 3235 + 2116*16384 = 34671779, B = 19970944786, arrivals 315/231. -/
theorem cell13_arrivals :
    iter 315 19970944786 = 1 ∧ iter 231 179738503073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19970944786 ↔ P 179738503073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 314, value 2. -/
theorem cell13_meet : iter 314 19970944786 = iter 314 179738503073 := by
  decide +kernel
/-- Cell 14 at j = 2116: u = 11427 + 2116*32768 = 69348515, B = 39944744722, arrivals 113/143. -/
theorem cell14_arrivals :
    iter 113 39944744722 = 1 ∧ iter 143 359502702497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39944744722 ↔ P 359502702497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 142, value 2. -/
theorem cell14_meet : iter 142 39944744722 = iter 142 359502702497 := by
  decide +kernel
/-- Cell 16 at j = 2116: u = 27811 + 2116*131072 = 277376163, B = 159768669970, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 159768669970 = 1 ∧ iter 177 1437918029729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159768669970 ↔ P 1437918029729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 4772. -/
theorem cell16_meet : iter 109 159768669970 = iter 109 1437918029729 := by
  decide +kernel
/-- Cell 17 at j = 2116: u = 224419 + 2116*262144 = 554921123, B = 319634566930, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 319634566930 = 1 ∧ iter 178 2876711102369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319634566930 ↔ P 2876711102369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 692. -/
theorem cell17_meet : iter 154 319634566930 = iter 154 2876711102369 := by
  decide +kernel
/-- Cell 18 at j = 2116: u = 93347 + 2116*524288 = 1109486755, B = 639064370962, arrivals 117/217. -/
theorem cell18_arrivals :
    iter 117 639064370962 = 1 ∧ iter 217 5751579338657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639064370962 ↔ P 5751579338657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 639064370962 = iter 216 5751579338657 := by
  decide +kernel
/-- Cell 28 at j = 2116: u = 409824419 + 2116*452984832 = 958925728931, B = 552341219864338, arrivals 168/260. -/
theorem cell28_arrivals :
    iter 168 552341219864338 = 1 ∧ iter 260 4971070978779041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552341219864338 ↔ P 4971070978779041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 552341219864338 = iter 259 4971070978779041 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2116: [0, 8, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2437714 ≠ iter k 21939425 ∧
    iter k 624275218 ≠ iter k 5618476961 ∧
    iter k 2496229138 ≠ iter k 22466062241 ∧
    iter k 9988763410 ≠ iter k 89898870689 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2116
