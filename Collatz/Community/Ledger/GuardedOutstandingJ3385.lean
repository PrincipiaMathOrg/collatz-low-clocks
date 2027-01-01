set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3385.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3385, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3385 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3385.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3385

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










/-- Cell 0 at j = 3385: u = 0 + 3385*2 = 6770, B = 3899602, arrivals 122/122. -/
theorem cell0_arrivals :
    iter 122 3899602 = 1 ∧ iter 122 35096417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3899602 ↔ P 35096417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 34742. -/
theorem cell0_meet : iter 29 3899602 = iter 29 35096417 := by
  decide +kernel
/-- Cell 1 at j = 3385: u = 1 + 3385*4 = 13541, B = 7799698, arrivals 134/299. -/
theorem cell1_arrivals :
    iter 134 7799698 = 1 ∧ iter 299 70197281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7799698 ↔ P 70197281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7799698 ≠ iter k 70197281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3385: u = 7 + 3385*8 = 27087, B = 15602194, arrivals 67/86. -/
theorem cell2_arrivals :
    iter 67 15602194 = 1 ∧ iter 86 140419745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15602194 ↔ P 140419745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15602194 ≠ iter k 140419745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3385: u = 11 + 3385*16 = 54171, B = 31202578, arrivals 87/106. -/
theorem cell3_arrivals :
    iter 87 31202578 = 1 ∧ iter 106 280823201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31202578 ↔ P 280823201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31202578 ≠ iter k 280823201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3385: u = 19 + 3385*32 = 108339, B = 62403346, arrivals 145/88. -/
theorem cell4_arrivals :
    iter 145 62403346 = 1 ∧ iter 88 561630113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62403346 ↔ P 561630113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62403346 ≠ iter k 561630113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3385: u = 3 + 3385*64 = 216643, B = 124786450, arrivals 154/146. -/
theorem cell5_arrivals :
    iter 154 124786450 = 1 ∧ iter 146 1123078049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124786450 ↔ P 1123078049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 124786450 = iter 153 1123078049 := by
  decide +kernel
/-- Cell 6 at j = 3385: u = 99 + 3385*128 = 433379, B = 249626386, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 249626386 = 1 ∧ iter 147 2246637473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249626386 ↔ P 2246637473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 28114679. -/
theorem cell6_meet : iter 19 249626386 = iter 19 2246637473 := by
  decide +kernel
/-- Cell 7 at j = 3385: u = 35 + 3385*256 = 866595, B = 499158802, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 499158802 = 1 ∧ iter 148 4492429217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499158802 ↔ P 4492429217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 74958365. -/
theorem cell7_meet : iter 17 499158802 = iter 17 4492429217 := by
  decide +kernel
/-- Cell 8 at j = 3385: u = 419 + 3385*512 = 1733539, B = 998518546, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 998518546 = 1 ∧ iter 125 8986666913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998518546 ↔ P 8986666913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 105671. -/
theorem cell8_meet : iter 56 998518546 = iter 56 8986666913 := by
  decide +kernel
/-- Cell 9 at j = 3385: u = 675 + 3385*1024 = 3466915, B = 1996943122, arrivals 112/142. -/
theorem cell9_arrivals :
    iter 112 1996943122 = 1 ∧ iter 142 17972488097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1996943122 ↔ P 17972488097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 1996943122 = iter 141 17972488097 := by
  decide +kernel
/-- Cell 10 at j = 3385: u = 163 + 3385*2048 = 6932643, B = 3993202450, arrivals 151/113. -/
theorem cell10_arrivals :
    iter 151 3993202450 = 1 ∧ iter 113 35938822049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3993202450 ↔ P 35938822049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3993202450 = iter 150 35938822049 := by
  decide +kernel
/-- Cell 11 at j = 3385: u = 1187 + 3385*4096 = 13866147, B = 7986900754, arrivals 309/133. -/
theorem cell11_arrivals :
    iter 309 7986900754 = 1 ∧ iter 133 71882106785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7986900754 ↔ P 71882106785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 308, value 2. -/
theorem cell11_meet : iter 308 7986900754 = iter 308 71882106785 := by
  decide +kernel
/-- Cell 12 at j = 3385: u = 7331 + 3385*8192 = 27737251, B = 15976656658, arrivals 129/145. -/
theorem cell12_arrivals :
    iter 129 15976656658 = 1 ∧ iter 145 143789909921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15976656658 ↔ P 143789909921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 15976656658 = iter 144 143789909921 := by
  decide +kernel
/-- Cell 13 at j = 3385: u = 3235 + 3385*16384 = 55463075, B = 31946731282, arrivals 238/162. -/
theorem cell13_arrivals :
    iter 238 31946731282 = 1 ∧ iter 162 287520581537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31946731282 ↔ P 287520581537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 31946731282 = iter 237 287520581537 := by
  decide +kernel
/-- Cell 14 at j = 3385: u = 11427 + 3385*32768 = 110931107, B = 63896317714, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 63896317714 = 1 ∧ iter 182 575066859425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63896317714 ↔ P 575066859425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 93793772. -/
theorem cell14_meet : iter 95 63896317714 = iter 95 575066859425 := by
  decide +kernel
/-- Cell 16 at j = 3385: u = 27811 + 3385*131072 = 443706531, B = 255574961938, arrivals 149/184. -/
theorem cell16_arrivals :
    iter 149 255574961938 = 1 ∧ iter 184 2300174657441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255574961938 ↔ P 2300174657441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 255574961938 ≠ iter k 2300174657441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3385: u = 224419 + 3385*262144 = 887581859, B = 511247150866, arrivals 120/250. -/
theorem cell17_arrivals :
    iter 120 511247150866 = 1 ∧ iter 250 4601224357793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511247150866 ↔ P 4601224357793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 249, value 2. -/
theorem cell17_meet : iter 249 511247150866 = iter 249 4601224357793 := by
  decide +kernel
/-- Cell 18 at j = 3385: u = 93347 + 3385*524288 = 1774808227, B = 1022289538834, arrivals 167/135. -/
theorem cell18_arrivals :
    iter 167 1022289538834 = 1 ∧ iter 135 9200605849505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022289538834 ↔ P 9200605849505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1022289538834 = iter 166 9200605849505 := by
  decide +kernel
/-- Cell 28 at j = 3385: u = 409824419 + 3385*452984832 = 1533763480739, B = 883447764905746, arrivals 229/267. -/
theorem cell28_arrivals :
    iter 229 883447764905746 = 1 ∧ iter 267 7951029884151713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883447764905746 ↔ P 7951029884151713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 883447764905746 = iter 266 7951029884151713 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3385: [1, 2, 3, 4, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7799698 ≠ iter k 70197281 ∧
    iter k 15602194 ≠ iter k 140419745 ∧
    iter k 31202578 ≠ iter k 280823201 ∧
    iter k 62403346 ≠ iter k 561630113 ∧
    iter k 255574961938 ≠ iter k 2300174657441 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3385
