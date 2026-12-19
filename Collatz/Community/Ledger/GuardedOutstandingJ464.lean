set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 464.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 464, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 464 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 464.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ464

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










/-- Cell 0 at j = 464: u = 0 + 464*2 = 928, B = 534610, arrivals 97/181. -/
theorem cell0_arrivals :
    iter 97 534610 = 1 ∧ iter 181 4811489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534610 ↔ P 4811489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 534610 = iter 180 4811489 := by
  decide +kernel
/-- Cell 1 at j = 464: u = 1 + 464*4 = 1857, B = 1069714, arrivals 82/117. -/
theorem cell1_arrivals :
    iter 82 1069714 = 1 ∧ iter 117 9627425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069714 ↔ P 9627425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1069714 ≠ iter k 9627425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 464: u = 7 + 464*8 = 3719, B = 2142226, arrivals 91/156. -/
theorem cell2_arrivals :
    iter 91 2142226 = 1 ∧ iter 156 19280033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2142226 ↔ P 19280033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2142226 ≠ iter k 19280033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 464: u = 11 + 464*16 = 7435, B = 4282642, arrivals 84/195. -/
theorem cell3_arrivals :
    iter 84 4282642 = 1 ∧ iter 195 38543777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4282642 ↔ P 38543777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4282642 ≠ iter k 38543777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 464: u = 19 + 464*32 = 14867, B = 8563474, arrivals 85/158. -/
theorem cell4_arrivals :
    iter 85 8563474 = 1 ∧ iter 158 77071265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8563474 ↔ P 77071265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8563474 ≠ iter k 77071265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 464: u = 3 + 464*64 = 29699, B = 17106706, arrivals 86/159. -/
theorem cell5_arrivals :
    iter 86 17106706 = 1 ∧ iter 159 153960353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17106706 ↔ P 153960353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17106706 ≠ iter k 153960353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 464: u = 99 + 464*128 = 59491, B = 34266898, arrivals 141/103. -/
theorem cell6_arrivals :
    iter 141 34266898 = 1 ∧ iter 103 308402081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34266898 ↔ P 308402081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 34266898 = iter 140 308402081 := by
  decide +kernel
/-- Cell 7 at j = 464: u = 35 + 464*256 = 118819, B = 68439826, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 68439826 = 1 ∧ iter 172 615958433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68439826 ↔ P 615958433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6851711. -/
theorem cell7_meet : iter 16 68439826 = iter 16 615958433 := by
  decide +kernel
/-- Cell 8 at j = 464: u = 419 + 464*512 = 237987, B = 137080594, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 137080594 = 1 ∧ iter 105 1233725345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137080594 ↔ P 1233725345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 10292654. -/
theorem cell8_meet : iter 18 137080594 = iter 18 1233725345 := by
  decide +kernel
/-- Cell 9 at j = 464: u = 675 + 464*1024 = 475811, B = 274067218, arrivals 136/182. -/
theorem cell9_arrivals :
    iter 136 274067218 = 1 ∧ iter 182 2466604961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274067218 ↔ P 2466604961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 274067218 = iter 181 2466604961 := by
  decide +kernel
/-- Cell 10 at j = 464: u = 163 + 464*2048 = 950435, B = 547450642, arrivals 107/126. -/
theorem cell10_arrivals :
    iter 107 547450642 = 1 ∧ iter 126 4927055777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547450642 ↔ P 4927055777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 547450642 ≠ iter k 4927055777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 464: u = 1187 + 464*4096 = 1901731, B = 1095397138, arrivals 76/165. -/
theorem cell11_arrivals :
    iter 76 1095397138 = 1 ∧ iter 165 9858574241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095397138 ↔ P 9858574241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1095397138 ≠ iter k 9858574241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 464: u = 7331 + 464*8192 = 3808419, B = 2193649426, arrivals 109/166. -/
theorem cell12_arrivals :
    iter 109 2193649426 = 1 ∧ iter 166 19742844833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2193649426 ↔ P 19742844833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2193649426 ≠ iter k 19742844833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 464: u = 3235 + 464*16384 = 7605411, B = 4380716818, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 4380716818 = 1 ∧ iter 167 39426451361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4380716818 ↔ P 39426451361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 32929616. -/
theorem cell13_meet : iter 34 4380716818 = iter 34 39426451361 := by
  decide +kernel
/-- Cell 14 at j = 464: u = 11427 + 464*32768 = 15215779, B = 8764288786, arrivals 187/176. -/
theorem cell14_arrivals :
    iter 187 8764288786 = 1 ∧ iter 176 78878599073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8764288786 ↔ P 78878599073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8764288786 ≠ iter k 78878599073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 464: u = 27811 + 464*131072 = 60845219, B = 35046846226, arrivals 113/181. -/
theorem cell16_arrivals :
    iter 113 35046846226 = 1 ∧ iter 181 315421616033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35046846226 ↔ P 315421616033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 35046846226 = iter 180 315421616033 := by
  decide +kernel
/-- Cell 17 at j = 464: u = 224419 + 464*262144 = 121859235, B = 70190919442, arrivals 82/152. -/
theorem cell17_arrivals :
    iter 82 70190919442 = 1 ∧ iter 152 631718274977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70190919442 ↔ P 631718274977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 151, value 2. -/
theorem cell17_meet : iter 151 70190919442 = iter 151 631718274977 := by
  decide +kernel
/-- Cell 18 at j = 464: u = 93347 + 464*524288 = 243362979, B = 140177075986, arrivals 153/180. -/
theorem cell18_arrivals :
    iter 153 140177075986 = 1 ∧ iter 180 1261593683873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140177075986 ↔ P 1261593683873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 140177075986 ≠ iter k 1261593683873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 464: u = 409824419 + 464*452984832 = 210594786467, B = 121302597005074, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 121302597005074 = 1 ∧ iter 158 1091723373045665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121302597005074 ↔ P 1091723373045665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 10142830649. -/
theorem cell28_meet : iter 50 121302597005074 = iter 50 1091723373045665 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 464: [1, 2, 3, 4, 5, 10, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1069714 ≠ iter k 9627425 ∧
    iter k 2142226 ≠ iter k 19280033 ∧
    iter k 4282642 ≠ iter k 38543777 ∧
    iter k 8563474 ≠ iter k 77071265 ∧
    iter k 17106706 ≠ iter k 153960353 ∧
    iter k 547450642 ≠ iter k 4927055777 ∧
    iter k 1095397138 ≠ iter k 9858574241 ∧
    iter k 2193649426 ≠ iter k 19742844833 ∧
    iter k 8764288786 ≠ iter k 78878599073 ∧
    iter k 140177075986 ≠ iter k 1261593683873 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ464
