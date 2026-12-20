set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 913.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 913, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 913 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 913.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ913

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










/-- Cell 0 at j = 913: u = 0 + 913*2 = 1826, B = 1051858, arrivals 109/147. -/
theorem cell0_arrivals :
    iter 109 1051858 = 1 ∧ iter 147 9466721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051858 ↔ P 9466721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 1051858 = iter 146 9466721 := by
  decide +kernel
/-- Cell 1 at j = 913: u = 1 + 913*4 = 3653, B = 2104210, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 2104210 = 1 ∧ iter 110 18937889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2104210 ↔ P 18937889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 5555. -/
theorem cell1_meet : iter 26 2104210 = iter 26 18937889 := by
  decide +kernel
/-- Cell 2 at j = 913: u = 7 + 913*8 = 7311, B = 4211218, arrivals 92/130. -/
theorem cell2_arrivals :
    iter 92 4211218 = 1 ∧ iter 130 37900961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4211218 ↔ P 37900961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 4211218 = iter 129 37900961 := by
  decide +kernel
/-- Cell 3 at j = 913: u = 11 + 913*16 = 14619, B = 8420626, arrivals 139/131. -/
theorem cell3_arrivals :
    iter 139 8420626 = 1 ∧ iter 131 75785633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8420626 ↔ P 75785633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 8420626 = iter 138 75785633 := by
  decide +kernel
/-- Cell 4 at j = 913: u = 19 + 913*32 = 29235, B = 16839442, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 16839442 = 1 ∧ iter 121 151554977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16839442 ↔ P 151554977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 675101. -/
theorem cell4_meet : iter 30 16839442 = iter 30 151554977 := by
  decide +kernel
/-- Cell 5 at j = 913: u = 3 + 913*64 = 58435, B = 33658642, arrivals 122/141. -/
theorem cell5_arrivals :
    iter 122 33658642 = 1 ∧ iter 141 302927777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33658642 ↔ P 302927777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33658642 ≠ iter k 302927777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 913: u = 99 + 913*128 = 116963, B = 67370770, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 67370770 = 1 ∧ iter 107 606336929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67370770 ↔ P 606336929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 5690828. -/
theorem cell6_meet : iter 21 67370770 = iter 21 606336929 := by
  decide +kernel
/-- Cell 7 at j = 913: u = 35 + 913*256 = 233763, B = 134647570, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 134647570 = 1 ∧ iter 154 1211828129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134647570 ↔ P 1211828129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 20219942. -/
theorem cell7_meet : iter 17 134647570 = iter 17 1211828129 := by
  decide +kernel
/-- Cell 8 at j = 913: u = 419 + 913*512 = 467875, B = 269496082, arrivals 163/109. -/
theorem cell8_arrivals :
    iter 163 269496082 = 1 ∧ iter 109 2425464737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269496082 ↔ P 2425464737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 269496082 = iter 162 2425464737 := by
  decide +kernel
/-- Cell 9 at j = 913: u = 675 + 913*1024 = 935587, B = 538898194, arrivals 137/110. -/
theorem cell9_arrivals :
    iter 137 538898194 = 1 ∧ iter 110 4850083745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538898194 ↔ P 4850083745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 538898194 ≠ iter k 4850083745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 913: u = 163 + 913*2048 = 1869987, B = 1077112594, arrivals 81/146. -/
theorem cell10_arrivals :
    iter 81 1077112594 = 1 ∧ iter 146 9694013345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077112594 ↔ P 9694013345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1077112594 ≠ iter k 9694013345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 913: u = 1187 + 913*4096 = 3740835, B = 2154721042, arrivals 204/169. -/
theorem cell11_arrivals :
    iter 204 2154721042 = 1 ∧ iter 169 19392489377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2154721042 ↔ P 19392489377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2154721042 ≠ iter k 19392489377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 913: u = 7331 + 913*8192 = 7486627, B = 4312297234, arrivals 102/159. -/
theorem cell12_arrivals :
    iter 102 4312297234 = 1 ∧ iter 159 38810675105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4312297234 ↔ P 38810675105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4312297234 ≠ iter k 38810675105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 913: u = 3235 + 913*16384 = 14961827, B = 8618012434, arrivals 133/171. -/
theorem cell13_arrivals :
    iter 133 8618012434 = 1 ∧ iter 171 77562111905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8618012434 ↔ P 77562111905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 8618012434 = iter 170 77562111905 := by
  decide +kernel
/-- Cell 14 at j = 913: u = 11427 + 913*32768 = 29928611, B = 17238880018, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 17238880018 = 1 ∧ iter 169 155149920161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17238880018 ↔ P 155149920161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 16418963. -/
theorem cell14_meet : iter 56 17238880018 = iter 56 155149920161 := by
  decide +kernel
/-- Cell 16 at j = 913: u = 27811 + 913*131072 = 119696547, B = 68945211154, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 68945211154 = 1 ∧ iter 182 620506900385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68945211154 ↔ P 620506900385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 1955. -/
theorem cell16_meet : iter 117 68945211154 = iter 117 620506900385 := by
  decide +kernel
/-- Cell 17 at j = 913: u = 224419 + 913*262144 = 239561891, B = 137987649298, arrivals 102/172. -/
theorem cell17_arrivals :
    iter 102 137987649298 = 1 ∧ iter 172 1241888843681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137987649298 ↔ P 1241888843681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 137987649298 = iter 171 1241888843681 := by
  decide +kernel
/-- Cell 18 at j = 913: u = 93347 + 913*524288 = 478768291, B = 275770535698, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 275770535698 = 1 ∧ iter 135 2481934821281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275770535698 ↔ P 2481934821281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 12311921. -/
theorem cell18_meet : iter 62 275770535698 = iter 62 2481934821281 := by
  decide +kernel
/-- Cell 28 at j = 913: u = 409824419 + 913*452984832 = 413984976035, B = 238455346196242, arrivals 143/143. -/
theorem cell28_arrivals :
    iter 143 238455346196242 = 1 ∧ iter 143 2146098115766177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238455346196242 ↔ P 2146098115766177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 119, value 20864. -/
theorem cell28_meet : iter 119 238455346196242 = iter 119 2146098115766177 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 913: [5, 9, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33658642 ≠ iter k 302927777 ∧
    iter k 538898194 ≠ iter k 4850083745 ∧
    iter k 1077112594 ≠ iter k 9694013345 ∧
    iter k 2154721042 ≠ iter k 19392489377 ∧
    iter k 4312297234 ≠ iter k 38810675105 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ913
