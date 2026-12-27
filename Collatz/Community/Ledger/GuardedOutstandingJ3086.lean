set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3086.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3086, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3086 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3086.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3086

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










/-- Cell 0 at j = 3086: u = 0 + 3086*2 = 6172, B = 3555154, arrivals 171/117. -/
theorem cell0_arrivals :
    iter 171 3555154 = 1 ∧ iter 117 31996385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3555154 ↔ P 31996385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3555154 = iter 170 31996385 := by
  decide +kernel
/-- Cell 1 at j = 3086: u = 1 + 3086*4 = 12345, B = 7110802, arrivals 99/83. -/
theorem cell1_arrivals :
    iter 99 7110802 = 1 ∧ iter 83 63997217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7110802 ↔ P 63997217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 7110802 = iter 98 63997217 := by
  decide +kernel
/-- Cell 2 at j = 3086: u = 7 + 3086*8 = 24695, B = 14224402, arrivals 100/154. -/
theorem cell2_arrivals :
    iter 100 14224402 = 1 ∧ iter 154 128019617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14224402 ↔ P 128019617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14224402 = iter 153 128019617 := by
  decide +kernel
/-- Cell 3 at j = 3086: u = 11 + 3086*16 = 49387, B = 28446994, arrivals 174/169. -/
theorem cell3_arrivals :
    iter 174 28446994 = 1 ∧ iter 169 256022945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28446994 ↔ P 256022945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28446994 ≠ iter k 256022945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3086: u = 19 + 3086*32 = 98771, B = 56892178, arrivals 156/175. -/
theorem cell4_arrivals :
    iter 156 56892178 = 1 ∧ iter 175 512029601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56892178 ↔ P 512029601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56892178 ≠ iter k 512029601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3086: u = 3 + 3086*64 = 197507, B = 113764114, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 113764114 = 1 ∧ iter 176 1023877025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113764114 ↔ P 1023877025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 47. -/
theorem cell5_meet : iter 110 113764114 = iter 110 1023877025 := by
  decide +kernel
/-- Cell 6 at j = 3086: u = 99 + 3086*128 = 395107, B = 227581714, arrivals 177/123. -/
theorem cell6_arrivals :
    iter 177 227581714 = 1 ∧ iter 123 2048235425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227581714 ↔ P 2048235425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 227581714 = iter 176 2048235425 := by
  decide +kernel
/-- Cell 7 at j = 3086: u = 35 + 3086*256 = 790051, B = 455069458, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 455069458 = 1 ∧ iter 178 4095625121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455069458 ↔ P 4095625121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 14414942. -/
theorem cell7_meet : iter 24 455069458 = iter 24 4095625121 := by
  decide +kernel
/-- Cell 8 at j = 3086: u = 419 + 3086*512 = 1580451, B = 910339858, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 910339858 = 1 ∧ iter 179 8193058721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910339858 ↔ P 8193058721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 102528875. -/
theorem cell8_meet : iter 19 910339858 = iter 19 8193058721 := by
  decide +kernel
/-- Cell 9 at j = 3086: u = 675 + 3086*1024 = 3160739, B = 1820585746, arrivals 180/199. -/
theorem cell9_arrivals :
    iter 180 1820585746 = 1 ∧ iter 199 16385271713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1820585746 ↔ P 16385271713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1820585746 ≠ iter k 16385271713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3086: u = 163 + 3086*2048 = 6320291, B = 3640487698, arrivals 181/181. -/
theorem cell10_arrivals :
    iter 181 3640487698 = 1 ∧ iter 181 32764389281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3640487698 ↔ P 32764389281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 47. -/
theorem cell10_meet : iter 115 3640487698 = iter 115 32764389281 := by
  decide +kernel
/-- Cell 11 at j = 3086: u = 1187 + 3086*4096 = 12641443, B = 7281471250, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7281471250 = 1 ∧ iter 182 65533241249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7281471250 ↔ P 65533241249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 25977476. -/
theorem cell11_meet : iter 43 7281471250 = iter 43 65533241249 := by
  decide +kernel
/-- Cell 12 at j = 3086: u = 7331 + 3086*8192 = 25287843, B = 14565797650, arrivals 110/183. -/
theorem cell12_arrivals :
    iter 110 14565797650 = 1 ∧ iter 183 131092178849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14565797650 ↔ P 131092178849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14565797650 ≠ iter k 131092178849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3086: u = 3235 + 3086*16384 = 50564259, B = 29125013266, arrivals 127/165. -/
theorem cell13_arrivals :
    iter 127 29125013266 = 1 ∧ iter 165 262125119393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29125013266 ↔ P 262125119393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 29125013266 = iter 164 262125119393 := by
  decide +kernel
/-- Cell 14 at j = 3086: u = 11427 + 3086*32768 = 101133475, B = 58252881682, arrivals 196/196. -/
theorem cell14_arrivals :
    iter 196 58252881682 = 1 ∧ iter 196 524275935137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58252881682 ↔ P 524275935137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 102, value 24743. -/
theorem cell14_meet : iter 102 58252881682 = iter 102 524275935137 := by
  decide +kernel
/-- Cell 16 at j = 3086: u = 27811 + 3086*131072 = 404516003, B = 233001217810, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 233001217810 = 1 ∧ iter 149 2097010960289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233001217810 ↔ P 2097010960289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 656796662. -/
theorem cell16_meet : iter 37 233001217810 = iter 37 2097010960289 := by
  decide +kernel
/-- Cell 17 at j = 3086: u = 224419 + 3086*262144 = 809200803, B = 466099662610, arrivals 188/199. -/
theorem cell17_arrivals :
    iter 188 466099662610 = 1 ∧ iter 199 4194896963489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466099662610 ↔ P 4194896963489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 466099662610 ≠ iter k 4194896963489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3086: u = 93347 + 3086*524288 = 1618046115, B = 931994562322, arrivals 132/189. -/
theorem cell18_arrivals :
    iter 132 931994562322 = 1 ∧ iter 189 8387951060897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931994562322 ↔ P 8387951060897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 931994562322 ≠ iter k 8387951060897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3086: u = 409824419 + 3086*452984832 = 1398321015971, B = 805432905199378, arrivals 305/140. -/
theorem cell28_arrivals :
    iter 305 805432905199378 = 1 ∧ iter 140 7248896146794401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805432905199378 ↔ P 7248896146794401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 805432905199378 ≠ iter k 7248896146794401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3086: [3, 4, 9, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28446994 ≠ iter k 256022945 ∧
    iter k 56892178 ≠ iter k 512029601 ∧
    iter k 1820585746 ≠ iter k 16385271713 ∧
    iter k 14565797650 ≠ iter k 131092178849 ∧
    iter k 466099662610 ≠ iter k 4194896963489 ∧
    iter k 931994562322 ≠ iter k 8387951060897 ∧
    iter k 805432905199378 ≠ iter k 7248896146794401 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3086
