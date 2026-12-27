set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1093.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1093, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1093 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1093.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1093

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










/-- Cell 0 at j = 1093: u = 0 + 1093*2 = 2186, B = 1259218, arrivals 41/114. -/
theorem cell0_arrivals :
    iter 41 1259218 = 1 ∧ iter 114 11332961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259218 ↔ P 11332961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1259218 ≠ iter k 11332961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1093: u = 1 + 1093*4 = 4373, B = 2518930, arrivals 104/77. -/
theorem cell1_arrivals :
    iter 104 2518930 = 1 ∧ iter 77 22670369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2518930 ↔ P 22670369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2518930 ≠ iter k 22670369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1093: u = 7 + 1093*8 = 8751, B = 5040658, arrivals 97/78. -/
theorem cell2_arrivals :
    iter 97 5040658 = 1 ∧ iter 78 45365921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5040658 ↔ P 45365921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5040658 ≠ iter k 45365921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1093: u = 11 + 1093*16 = 17499, B = 10079506, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 10079506 = 1 ∧ iter 163 90715553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10079506 ↔ P 90715553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 808184. -/
theorem cell3_meet : iter 29 10079506 = iter 29 90715553 := by
  decide +kernel
/-- Cell 4 at j = 1093: u = 19 + 1093*32 = 34995, B = 20157202, arrivals 99/259. -/
theorem cell4_arrivals :
    iter 99 20157202 = 1 ∧ iter 259 181414817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20157202 ↔ P 181414817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 258, value 2. -/
theorem cell4_meet : iter 258 20157202 = iter 258 181414817 := by
  decide +kernel
/-- Cell 5 at j = 1093: u = 3 + 1093*64 = 69955, B = 40294162, arrivals 108/146. -/
theorem cell5_arrivals :
    iter 108 40294162 = 1 ∧ iter 146 362647457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40294162 ↔ P 362647457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 40294162 = iter 145 362647457 := by
  decide +kernel
/-- Cell 6 at j = 1093: u = 99 + 1093*128 = 140003, B = 80641810, arrivals 109/161. -/
theorem cell6_arrivals :
    iter 109 80641810 = 1 ∧ iter 161 725776289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80641810 ↔ P 725776289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 80641810 = iter 160 725776289 := by
  decide +kernel
/-- Cell 7 at j = 1093: u = 35 + 1093*256 = 279843, B = 161189650, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 161189650 = 1 ∧ iter 167 1450706849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161189650 ↔ P 1450706849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 4308104. -/
theorem cell7_meet : iter 29 161189650 = iter 29 1450706849 := by
  decide +kernel
/-- Cell 8 at j = 1093: u = 419 + 1093*512 = 560035, B = 322580242, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 322580242 = 1 ∧ iter 187 2903222177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322580242 ↔ P 2903222177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 111, value 587. -/
theorem cell8_meet : iter 111 322580242 = iter 111 2903222177 := by
  decide +kernel
/-- Cell 9 at j = 1093: u = 675 + 1093*1024 = 1119907, B = 645066514, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 645066514 = 1 ∧ iter 142 5805598625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645066514 ↔ P 5805598625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 2873441. -/
theorem cell9_meet : iter 30 645066514 = iter 30 5805598625 := by
  decide +kernel
/-- Cell 10 at j = 1093: u = 163 + 1093*2048 = 2238627, B = 1289449234, arrivals 143/189. -/
theorem cell10_arrivals :
    iter 143 1289449234 = 1 ∧ iter 189 11605043105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1289449234 ↔ P 11605043105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 1289449234 = iter 188 11605043105 := by
  decide +kernel
/-- Cell 11 at j = 1093: u = 1187 + 1093*4096 = 4478115, B = 2579394322, arrivals 117/166. -/
theorem cell11_arrivals :
    iter 117 2579394322 = 1 ∧ iter 166 23214548897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2579394322 ↔ P 23214548897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2579394322 ≠ iter k 23214548897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1093: u = 7331 + 1093*8192 = 8961187, B = 5161643794, arrivals 145/199. -/
theorem cell12_arrivals :
    iter 145 5161643794 = 1 ∧ iter 199 46454794145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5161643794 ↔ P 46454794145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 5161643794 = iter 198 46454794145 := by
  decide +kernel
/-- Cell 13 at j = 1093: u = 3235 + 1093*16384 = 17910947, B = 10316705554, arrivals 116/154. -/
theorem cell13_arrivals :
    iter 116 10316705554 = 1 ∧ iter 154 92850349985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10316705554 ↔ P 92850349985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 10316705554 = iter 153 92850349985 := by
  decide +kernel
/-- Cell 14 at j = 1093: u = 11427 + 1093*32768 = 35826851, B = 20636266258, arrivals 166/147. -/
theorem cell14_arrivals :
    iter 166 20636266258 = 1 ∧ iter 147 185726396321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20636266258 ↔ P 185726396321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20636266258 ≠ iter k 185726396321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1093: u = 27811 + 1093*131072 = 143289507, B = 82534756114, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 82534756114 = 1 ∧ iter 149 742812805025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82534756114 ↔ P 742812805025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 163955. -/
theorem cell16_meet : iter 76 82534756114 = iter 76 742812805025 := by
  decide +kernel
/-- Cell 17 at j = 1093: u = 224419 + 1093*262144 = 286747811, B = 165166739218, arrivals 158/196. -/
theorem cell17_arrivals :
    iter 158 165166739218 = 1 ∧ iter 196 1486500652961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165166739218 ↔ P 1486500652961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 165166739218 = iter 195 1486500652961 := by
  decide +kernel
/-- Cell 18 at j = 1093: u = 93347 + 1093*524288 = 573140131, B = 330128715538, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 330128715538 = 1 ∧ iter 178 2971158439841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330128715538 ↔ P 2971158439841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 53119496. -/
theorem cell18_meet : iter 76 330128715538 = iter 76 2971158439841 := by
  decide +kernel
/-- Cell 28 at j = 1093: u = 409824419 + 1093*452984832 = 495522245795, B = 285420813578002, arrivals 248/164. -/
theorem cell28_arrivals :
    iter 248 285420813578002 = 1 ∧ iter 164 2568787322202017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285420813578002 ↔ P 2568787322202017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 285420813578002 = iter 247 2568787322202017 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1093: [0, 1, 2, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1259218 ≠ iter k 11332961 ∧
    iter k 2518930 ≠ iter k 22670369 ∧
    iter k 5040658 ≠ iter k 45365921 ∧
    iter k 2579394322 ≠ iter k 23214548897 ∧
    iter k 20636266258 ≠ iter k 185726396321 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1093
