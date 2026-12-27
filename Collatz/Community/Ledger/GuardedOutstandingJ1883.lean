set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1883.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1883, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1883 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1883.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1883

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










/-- Cell 0 at j = 1883: u = 0 + 1883*2 = 3766, B = 2169298, arrivals 110/118. -/
theorem cell0_arrivals :
    iter 110 2169298 = 1 ∧ iter 118 19523681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2169298 ↔ P 19523681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2169298 = iter 117 19523681 := by
  decide +kernel
/-- Cell 1 at j = 1883: u = 1 + 1883*4 = 7533, B = 4339090, arrivals 54/138. -/
theorem cell1_arrivals :
    iter 54 4339090 = 1 ∧ iter 138 39051809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4339090 ↔ P 39051809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4339090 = iter 137 39051809 := by
  decide +kernel
/-- Cell 2 at j = 1883: u = 7 + 1883*8 = 15071, B = 8680978, arrivals 139/82. -/
theorem cell2_arrivals :
    iter 139 8680978 = 1 ∧ iter 82 78128801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8680978 ↔ P 78128801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8680978 ≠ iter k 78128801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1883: u = 11 + 1883*16 = 30139, B = 17360146, arrivals 83/148. -/
theorem cell3_arrivals :
    iter 83 17360146 = 1 ∧ iter 148 156241313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17360146 ↔ P 156241313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17360146 ≠ iter k 156241313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1883: u = 19 + 1883*32 = 60275, B = 34718482, arrivals 168/141. -/
theorem cell4_arrivals :
    iter 168 34718482 = 1 ∧ iter 141 312466337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34718482 ↔ P 312466337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34718482 ≠ iter k 312466337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1883: u = 3 + 1883*64 = 120515, B = 69416722, arrivals 161/161. -/
theorem cell5_arrivals :
    iter 161 69416722 = 1 ∧ iter 161 624750497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69416722 ↔ P 624750497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 8462738. -/
theorem cell5_meet : iter 49 69416722 = iter 49 624750497 := by
  decide +kernel
/-- Cell 6 at j = 1883: u = 99 + 1883*128 = 241123, B = 138886930, arrivals 151/143. -/
theorem cell6_arrivals :
    iter 151 138886930 = 1 ∧ iter 143 1249982369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138886930 ↔ P 1249982369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 138886930 = iter 150 1249982369 := by
  decide +kernel
/-- Cell 7 at j = 1883: u = 35 + 1883*256 = 482083, B = 277679890, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 277679890 = 1 ∧ iter 125 2499119009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277679890 ↔ P 2499119009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 105, value 3584. -/
theorem cell7_meet : iter 105 277679890 = iter 105 2499119009 := by
  decide +kernel
/-- Cell 8 at j = 1883: u = 419 + 1883*512 = 964515, B = 555560722, arrivals 183/91. -/
theorem cell8_arrivals :
    iter 183 555560722 = 1 ∧ iter 91 5000046497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555560722 ↔ P 5000046497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 555560722 = iter 182 5000046497 := by
  decide +kernel
/-- Cell 9 at j = 1883: u = 675 + 1883*1024 = 1928867, B = 1111027474, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1111027474 = 1 ∧ iter 127 9999247265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111027474 ↔ P 9999247265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 782957. -/
theorem cell9_meet : iter 39 1111027474 = iter 39 9999247265 := by
  decide +kernel
/-- Cell 10 at j = 1883: u = 163 + 1883*2048 = 3856547, B = 2221371154, arrivals 128/212. -/
theorem cell10_arrivals :
    iter 128 2221371154 = 1 ∧ iter 212 19992340385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2221371154 ↔ P 19992340385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2221371154 = iter 211 19992340385 := by
  decide +kernel
/-- Cell 11 at j = 1883: u = 1187 + 1883*4096 = 7713955, B = 4443238162, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4443238162 = 1 ∧ iter 156 39989143457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4443238162 ↔ P 39989143457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 2507798. -/
theorem cell11_meet : iter 52 4443238162 = iter 52 39989143457 := by
  decide +kernel
/-- Cell 12 at j = 1883: u = 7331 + 1883*8192 = 15432867, B = 8889331474, arrivals 160/187. -/
theorem cell12_arrivals :
    iter 160 8889331474 = 1 ∧ iter 187 80003983265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8889331474 ↔ P 80003983265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8889331474 ≠ iter k 80003983265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1883: u = 3235 + 1883*16384 = 30854307, B = 17772080914, arrivals 112/158. -/
theorem cell13_arrivals :
    iter 112 17772080914 = 1 ∧ iter 158 159948728225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17772080914 ↔ P 159948728225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 17772080914 = iter 157 159948728225 := by
  decide +kernel
/-- Cell 14 at j = 1883: u = 11427 + 1883*32768 = 61713571, B = 35547016978, arrivals 146/159. -/
theorem cell14_arrivals :
    iter 146 35547016978 = 1 ∧ iter 159 319923152801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35547016978 ↔ P 319923152801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35547016978 ≠ iter k 319923152801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1883: u = 27811 + 1883*131072 = 246836387, B = 142177758994, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 142177758994 = 1 ∧ iter 172 1279599830945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142177758994 ↔ P 1279599830945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 281479547. -/
theorem cell16_meet : iter 28 142177758994 = iter 28 1279599830945 := by
  decide +kernel
/-- Cell 17 at j = 1883: u = 224419 + 1883*262144 = 493841571, B = 284452744978, arrivals 181/181. -/
theorem cell17_arrivals :
    iter 181 284452744978 = 1 ∧ iter 181 2560074704801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284452744978 ↔ P 2560074704801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 141, value 767. -/
theorem cell17_meet : iter 141 284452744978 = iter 141 2560074704801 := by
  decide +kernel
/-- Cell 18 at j = 1883: u = 93347 + 1883*524288 = 987327651, B = 568700727058, arrivals 155/166. -/
theorem cell18_arrivals :
    iter 155 568700727058 = 1 ∧ iter 166 5118306543521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568700727058 ↔ P 5118306543521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 568700727058 ≠ iter k 5118306543521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1883: u = 409824419 + 1883*452984832 = 853380263075, B = 491547031531282, arrivals 244/347. -/
theorem cell28_arrivals :
    iter 244 491547031531282 = 1 ∧ iter 347 4423923283781537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491547031531282 ↔ P 4423923283781537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 491547031531282 ≠ iter k 4423923283781537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1883: [2, 3, 4, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8680978 ≠ iter k 78128801 ∧
    iter k 17360146 ≠ iter k 156241313 ∧
    iter k 34718482 ≠ iter k 312466337 ∧
    iter k 8889331474 ≠ iter k 80003983265 ∧
    iter k 35547016978 ≠ iter k 319923152801 ∧
    iter k 568700727058 ≠ iter k 5118306543521 ∧
    iter k 491547031531282 ≠ iter k 4423923283781537 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1883
