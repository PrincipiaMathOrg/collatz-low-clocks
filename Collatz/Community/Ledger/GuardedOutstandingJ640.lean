set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 640.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 640, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 640 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 640.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ640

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










/-- Cell 0 at j = 640: u = 0 + 640*2 = 1280, B = 737362, arrivals 156/221. -/
theorem cell0_arrivals :
    iter 156 737362 = 1 ∧ iter 221 6636257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737362 ↔ P 6636257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 737362 ≠ iter k 6636257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 640: u = 1 + 640*4 = 2561, B = 1475218, arrivals 165/165. -/
theorem cell1_arrivals :
    iter 165 1475218 = 1 ∧ iter 165 13276961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1475218 ↔ P 13276961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 49, value 6662. -/
theorem cell1_meet : iter 49 1475218 = iter 49 13276961 := by
  decide +kernel
/-- Cell 2 at j = 640: u = 7 + 640*8 = 5127, B = 2953234, arrivals 120/82. -/
theorem cell2_arrivals :
    iter 120 2953234 = 1 ∧ iter 82 26579105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2953234 ↔ P 26579105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 2953234 = iter 119 26579105 := by
  decide +kernel
/-- Cell 3 at j = 640: u = 11 + 640*16 = 10251, B = 5904658, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 5904658 = 1 ∧ iter 113 53141921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5904658 ↔ P 53141921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 379181. -/
theorem cell3_meet : iter 42 5904658 = iter 42 53141921 := by
  decide +kernel
/-- Cell 4 at j = 640: u = 19 + 640*32 = 20499, B = 11807506, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 11807506 = 1 ∧ iter 98 106267553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11807506 ↔ P 106267553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 29990. -/
theorem cell4_meet : iter 53 11807506 = iter 53 106267553 := by
  decide +kernel
/-- Cell 5 at j = 640: u = 3 + 640*64 = 40963, B = 23594770, arrivals 161/161. -/
theorem cell5_arrivals :
    iter 161 23594770 = 1 ∧ iter 161 212352929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23594770 ↔ P 212352929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 39953. -/
theorem cell5_meet : iter 52 23594770 = iter 52 212352929 := by
  decide +kernel
/-- Cell 6 at j = 640: u = 99 + 640*128 = 82019, B = 47243026, arrivals 100/124. -/
theorem cell6_arrivals :
    iter 100 47243026 = 1 ∧ iter 124 425187233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47243026 ↔ P 425187233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 47243026 = iter 123 425187233 := by
  decide +kernel
/-- Cell 7 at j = 640: u = 35 + 640*256 = 163875, B = 94392082, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 94392082 = 1 ∧ iter 163 849528737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94392082 ↔ P 849528737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9449867. -/
theorem cell7_meet : iter 16 94392082 = iter 16 849528737 := by
  decide +kernel
/-- Cell 8 at j = 640: u = 419 + 640*512 = 328099, B = 188985106, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 188985106 = 1 ∧ iter 126 1700865953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188985106 ↔ P 1700865953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 14189888. -/
theorem cell8_meet : iter 18 188985106 = iter 18 1700865953 := by
  decide +kernel
/-- Cell 9 at j = 640: u = 675 + 640*1024 = 656035, B = 377876242, arrivals 135/211. -/
theorem cell9_arrivals :
    iter 135 377876242 = 1 ∧ iter 211 3400886177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377876242 ↔ P 3400886177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 210, value 2. -/
theorem cell9_meet : iter 210 377876242 = iter 210 3400886177 := by
  decide +kernel
/-- Cell 10 at j = 640: u = 163 + 640*2048 = 1310883, B = 755068690, arrivals 174/231. -/
theorem cell10_arrivals :
    iter 174 755068690 = 1 ∧ iter 231 6795618209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755068690 ↔ P 6795618209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 755068690 ≠ iter k 6795618209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 640: u = 1187 + 640*4096 = 2622627, B = 1510633234, arrivals 83/167. -/
theorem cell11_arrivals :
    iter 83 1510633234 = 1 ∧ iter 167 13595699105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1510633234 ↔ P 13595699105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 1510633234 = iter 166 13595699105 := by
  decide +kernel
/-- Cell 12 at j = 640: u = 7331 + 640*8192 = 5250211, B = 3024121618, arrivals 92/122. -/
theorem cell12_arrivals :
    iter 92 3024121618 = 1 ∧ iter 122 27217094561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3024121618 ↔ P 27217094561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 2. -/
theorem cell12_meet : iter 121 3024121618 = iter 121 27217094561 := by
  decide +kernel
/-- Cell 13 at j = 640: u = 3235 + 640*16384 = 10488995, B = 6041661202, arrivals 107/112. -/
theorem cell13_arrivals :
    iter 107 6041661202 = 1 ∧ iter 112 54374950817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6041661202 ↔ P 54374950817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6041661202 ≠ iter k 54374950817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 640: u = 11427 + 640*32768 = 20982947, B = 12086177554, arrivals 178/208. -/
theorem cell14_arrivals :
    iter 178 12086177554 = 1 ∧ iter 208 108775597985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12086177554 ↔ P 108775597985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 12086177554 = iter 207 108775597985 := by
  decide +kernel
/-- Cell 16 at j = 640: u = 27811 + 640*131072 = 83913891, B = 48334401298, arrivals 172/237. -/
theorem cell16_arrivals :
    iter 172 48334401298 = 1 ∧ iter 237 435009611681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48334401298 ↔ P 435009611681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 48334401298 ≠ iter k 435009611681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 640: u = 224419 + 640*262144 = 167996579, B = 96766029586, arrivals 181/181. -/
theorem cell17_arrivals :
    iter 181 96766029586 = 1 ∧ iter 181 870894266273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96766029586 ↔ P 870894266273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 53336. -/
theorem cell17_meet : iter 62 96766029586 = iter 62 870894266273 := by
  decide +kernel
/-- Cell 18 at j = 640: u = 93347 + 640*524288 = 335637667, B = 193327296274, arrivals 193/220. -/
theorem cell18_arrivals :
    iter 193 193327296274 = 1 ∧ iter 220 1739945666465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193327296274 ↔ P 1739945666465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 193327296274 ≠ iter k 1739945666465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 640: u = 409824419 + 640*452984832 = 290320116899, B = 167224387333906, arrivals 290/290. -/
theorem cell28_arrivals :
    iter 290 167224387333906 = 1 ∧ iter 290 1505019486005153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167224387333906 ↔ P 1505019486005153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 40360951046. -/
theorem cell28_meet : iter 77 167224387333906 = iter 77 1505019486005153 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 640: [0, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 737362 ≠ iter k 6636257 ∧
    iter k 755068690 ≠ iter k 6795618209 ∧
    iter k 6041661202 ≠ iter k 54374950817 ∧
    iter k 48334401298 ≠ iter k 435009611681 ∧
    iter k 193327296274 ≠ iter k 1739945666465 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ640
