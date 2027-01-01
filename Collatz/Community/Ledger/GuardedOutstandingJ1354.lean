set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1354.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1354, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1354 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1354.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1354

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










/-- Cell 0 at j = 1354: u = 0 + 1354*2 = 2708, B = 1559890, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 1559890 = 1 ∧ iter 119 14039009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1559890 ↔ P 14039009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 39575. -/
theorem cell0_meet : iter 37 1559890 = iter 37 14039009 := by
  decide +kernel
/-- Cell 1 at j = 1354: u = 1 + 1354*4 = 5417, B = 3120274, arrivals 120/136. -/
theorem cell1_arrivals :
    iter 120 3120274 = 1 ∧ iter 136 28082465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3120274 ↔ P 28082465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3120274 = iter 135 28082465 := by
  decide +kernel
/-- Cell 2 at j = 1354: u = 7 + 1354*8 = 10839, B = 6243346, arrivals 91/194. -/
theorem cell2_arrivals :
    iter 91 6243346 = 1 ∧ iter 194 56190113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6243346 ↔ P 56190113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6243346 ≠ iter k 56190113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1354: u = 11 + 1354*16 = 21675, B = 12484882, arrivals 138/195. -/
theorem cell3_arrivals :
    iter 138 12484882 = 1 ∧ iter 195 112363937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12484882 ↔ P 112363937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12484882 ≠ iter k 112363937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1354: u = 19 + 1354*32 = 43347, B = 24967954, arrivals 107/196. -/
theorem cell4_arrivals :
    iter 107 24967954 = 1 ∧ iter 196 224711585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24967954 ↔ P 224711585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24967954 ≠ iter k 224711585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1354: u = 3 + 1354*64 = 86659, B = 49915666, arrivals 224/124. -/
theorem cell5_arrivals :
    iter 224 49915666 = 1 ∧ iter 124 449240993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49915666 ↔ P 449240993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 223, value 2. -/
theorem cell5_meet : iter 223 49915666 = iter 223 449240993 := by
  decide +kernel
/-- Cell 6 at j = 1354: u = 99 + 1354*128 = 173411, B = 99884818, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 99884818 = 1 ∧ iter 141 898963361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99884818 ↔ P 898963361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 6327974. -/
theorem cell6_meet : iter 23 99884818 = iter 23 898963361 := by
  decide +kernel
/-- Cell 7 at j = 1354: u = 35 + 1354*256 = 346659, B = 199675666, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 199675666 = 1 ∧ iter 96 1797080993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199675666 ↔ P 1797080993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 375239. -/
theorem cell7_meet : iter 36 199675666 = iter 36 1797080993 := by
  decide +kernel
/-- Cell 8 at j = 1354: u = 419 + 1354*512 = 693667, B = 399552274, arrivals 111/162. -/
theorem cell8_arrivals :
    iter 111 399552274 = 1 ∧ iter 162 3595970465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399552274 ↔ P 3595970465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 399552274 ≠ iter k 3595970465 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1354: u = 675 + 1354*1024 = 1387171, B = 799010578, arrivals 228/98. -/
theorem cell9_arrivals :
    iter 228 799010578 = 1 ∧ iter 98 7191095201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799010578 ↔ P 7191095201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 227, value 2. -/
theorem cell9_meet : iter 227 799010578 = iter 227 7191095201 := by
  decide +kernel
/-- Cell 10 at j = 1354: u = 163 + 1354*2048 = 2773155, B = 1597337362, arrivals 99/267. -/
theorem cell10_arrivals :
    iter 99 1597337362 = 1 ∧ iter 267 14376036257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1597337362 ↔ P 14376036257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 266, value 2. -/
theorem cell10_meet : iter 266 1597337362 = iter 266 14376036257 := by
  decide +kernel
/-- Cell 11 at j = 1354: u = 1187 + 1354*4096 = 5547171, B = 3195170578, arrivals 130/203. -/
theorem cell11_arrivals :
    iter 130 3195170578 = 1 ∧ iter 203 28756535201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3195170578 ↔ P 28756535201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3195170578 ≠ iter k 28756535201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1354: u = 7331 + 1354*8192 = 11099299, B = 6393196306, arrivals 204/204. -/
theorem cell12_arrivals :
    iter 204 6393196306 = 1 ∧ iter 204 57538766753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6393196306 ↔ P 57538766753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 104, value 6113. -/
theorem cell12_meet : iter 104 6393196306 = iter 104 57538766753 := by
  decide +kernel
/-- Cell 13 at j = 1354: u = 3235 + 1354*16384 = 22187171, B = 12779810578, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 12779810578 = 1 ∧ iter 148 115018295201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12779810578 ↔ P 115018295201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 106, value 1019. -/
theorem cell13_meet : iter 106 12779810578 = iter 106 115018295201 := by
  decide +kernel
/-- Cell 14 at j = 1354: u = 11427 + 1354*32768 = 44379299, B = 25562476306, arrivals 225/171. -/
theorem cell14_arrivals :
    iter 225 25562476306 = 1 ∧ iter 171 230062286753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25562476306 ↔ P 230062286753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 25562476306 = iter 224 230062286753 := by
  decide +kernel
/-- Cell 16 at j = 1354: u = 27811 + 1354*131072 = 177499299, B = 102239596306, arrivals 151/151. -/
theorem cell16_arrivals :
    iter 151 102239596306 = 1 ∧ iter 151 920156366753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102239596306 ↔ P 920156366753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 9038. -/
theorem cell16_meet : iter 90 102239596306 = iter 90 920156366753 := by
  decide +kernel
/-- Cell 17 at j = 1354: u = 224419 + 1354*262144 = 355167395, B = 204576419602, arrivals 220/152. -/
theorem cell17_arrivals :
    iter 220 204576419602 = 1 ∧ iter 152 1841187776417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204576419602 ↔ P 1841187776417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 204576419602 = iter 219 1841187776417 := by
  decide +kernel
/-- Cell 18 at j = 1354: u = 93347 + 1354*524288 = 709979299, B = 408948076306, arrivals 153/175. -/
theorem cell18_arrivals :
    iter 153 408948076306 = 1 ∧ iter 175 3680532686753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408948076306 ↔ P 3680532686753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 408948076306 = iter 174 3680532686753 := by
  decide +kernel
/-- Cell 28 at j = 1354: u = 409824419 + 1354*452984832 = 613751286947, B = 353520741281554, arrivals 234/223. -/
theorem cell28_arrivals :
    iter 234 353520741281554 = 1 ∧ iter 223 3181686671533985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353520741281554 ↔ P 3181686671533985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 353520741281554 ≠ iter k 3181686671533985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1354: [2, 3, 4, 8, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6243346 ≠ iter k 56190113 ∧
    iter k 12484882 ≠ iter k 112363937 ∧
    iter k 24967954 ≠ iter k 224711585 ∧
    iter k 399552274 ≠ iter k 3595970465 ∧
    iter k 3195170578 ≠ iter k 28756535201 ∧
    iter k 353520741281554 ≠ iter k 3181686671533985 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1354
