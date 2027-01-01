set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2998.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2998, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2998 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2998.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2998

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










/-- Cell 0 at j = 2998: u = 0 + 2998*2 = 5996, B = 3453778, arrivals 190/144. -/
theorem cell0_arrivals :
    iter 190 3453778 = 1 ∧ iter 144 31084001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3453778 ↔ P 31084001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 189, value 2. -/
theorem cell0_meet : iter 189 3453778 = iter 189 31084001 := by
  decide +kernel
/-- Cell 1 at j = 2998: u = 1 + 2998*4 = 11993, B = 6908050, arrivals 69/69. -/
theorem cell1_arrivals :
    iter 69 6908050 = 1 ∧ iter 69 62172449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6908050 ↔ P 62172449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 11540. -/
theorem cell1_meet : iter 33 6908050 = iter 33 62172449 := by
  decide +kernel
/-- Cell 2 at j = 2998: u = 7 + 2998*8 = 23991, B = 13818898, arrivals 108/203. -/
theorem cell2_arrivals :
    iter 108 13818898 = 1 ∧ iter 203 124370081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13818898 ↔ P 124370081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13818898 ≠ iter k 124370081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2998: u = 11 + 2998*16 = 47979, B = 27635986, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27635986 = 1 ∧ iter 109 248723873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27635986 ↔ P 248723873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 2132048. -/
theorem cell3_meet : iter 56 27635986 = iter 56 248723873 := by
  decide +kernel
/-- Cell 4 at j = 2998: u = 19 + 2998*32 = 95955, B = 55270162, arrivals 110/186. -/
theorem cell4_arrivals :
    iter 110 55270162 = 1 ∧ iter 186 497431457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55270162 ↔ P 497431457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 55270162 = iter 185 497431457 := by
  decide +kernel
/-- Cell 5 at j = 2998: u = 3 + 2998*64 = 191875, B = 110520082, arrivals 195/149. -/
theorem cell5_arrivals :
    iter 195 110520082 = 1 ∧ iter 149 994680737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110520082 ↔ P 994680737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 110520082 = iter 194 994680737 := by
  decide +kernel
/-- Cell 6 at j = 2998: u = 99 + 2998*128 = 383843, B = 221093650, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 221093650 = 1 ∧ iter 112 1989842849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221093650 ↔ P 1989842849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 533027. -/
theorem cell6_meet : iter 61 221093650 = iter 61 1989842849 := by
  decide +kernel
/-- Cell 7 at j = 2998: u = 35 + 2998*256 = 767523, B = 442093330, arrivals 197/132. -/
theorem cell7_arrivals :
    iter 197 442093330 = 1 ∧ iter 132 3978839969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442093330 ↔ P 3978839969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 442093330 ≠ iter k 3978839969 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2998: u = 419 + 2998*512 = 1535395, B = 884387602, arrivals 128/114. -/
theorem cell8_arrivals :
    iter 128 884387602 = 1 ∧ iter 114 7959488417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884387602 ↔ P 7959488417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 884387602 = iter 127 7959488417 := by
  decide +kernel
/-- Cell 9 at j = 2998: u = 675 + 2998*1024 = 3070627, B = 1768681234, arrivals 199/191. -/
theorem cell9_arrivals :
    iter 199 1768681234 = 1 ∧ iter 191 15918131105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1768681234 ↔ P 15918131105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1768681234 = iter 198 15918131105 := by
  decide +kernel
/-- Cell 10 at j = 2998: u = 163 + 2998*2048 = 6140067, B = 3536678674, arrivals 116/116. -/
theorem cell10_arrivals :
    iter 116 3536678674 = 1 ∧ iter 116 31830108065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3536678674 ↔ P 31830108065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 591446. -/
theorem cell10_meet : iter 49 3536678674 = iter 49 31830108065 := by
  decide +kernel
/-- Cell 11 at j = 2998: u = 1187 + 2998*4096 = 12280995, B = 7073853202, arrivals 82/193. -/
theorem cell11_arrivals :
    iter 82 7073853202 = 1 ∧ iter 193 63664678817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7073853202 ↔ P 63664678817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7073853202 ≠ iter k 63664678817 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2998: u = 7331 + 2998*8192 = 24566947, B = 14150561554, arrivals 118/213. -/
theorem cell12_arrivals :
    iter 118 14150561554 = 1 ∧ iter 213 127355053985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14150561554 ↔ P 127355053985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14150561554 ≠ iter k 127355053985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2998: u = 3235 + 2998*16384 = 49122467, B = 28294541074, arrivals 133/149. -/
theorem cell13_arrivals :
    iter 133 28294541074 = 1 ∧ iter 149 254650869665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28294541074 ↔ P 254650869665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 28294541074 = iter 148 254650869665 := by
  decide +kernel
/-- Cell 14 at j = 2998: u = 11427 + 2998*32768 = 98249891, B = 56591937298, arrivals 204/166. -/
theorem cell14_arrivals :
    iter 204 56591937298 = 1 ∧ iter 166 509327435681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56591937298 ↔ P 509327435681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 56591937298 = iter 203 509327435681 := by
  decide +kernel
/-- Cell 16 at j = 2998: u = 27811 + 2998*131072 = 392981667, B = 226357440274, arrivals 236/160. -/
theorem cell16_arrivals :
    iter 236 226357440274 = 1 ∧ iter 160 2037216962465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226357440274 ↔ P 2037216962465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 235, value 2. -/
theorem cell16_meet : iter 235 226357440274 = iter 235 2037216962465 := by
  decide +kernel
/-- Cell 17 at j = 2998: u = 224419 + 2998*262144 = 786132131, B = 452812107538, arrivals 123/199. -/
theorem cell17_arrivals :
    iter 123 452812107538 = 1 ∧ iter 199 4075308967841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452812107538 ↔ P 4075308967841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 452812107538 = iter 198 4075308967841 := by
  decide +kernel
/-- Cell 18 at j = 2998: u = 93347 + 2998*524288 = 1571908771, B = 905419452178, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 905419452178 = 1 ∧ iter 154 8148775069601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905419452178 ↔ P 8148775069601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 20. -/
theorem cell18_meet : iter 148 905419452178 = iter 148 8148775069601 := by
  decide +kernel
/-- Cell 28 at j = 2998: u = 409824419 + 2998*452984832 = 1358458350755, B = 782472010034962, arrivals 175/159. -/
theorem cell28_arrivals :
    iter 175 782472010034962 = 1 ∧ iter 159 7042248090314657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782472010034962 ↔ P 7042248090314657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2. -/
theorem cell28_meet : iter 174 782472010034962 = iter 174 7042248090314657 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2998: [2, 7, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13818898 ≠ iter k 124370081 ∧
    iter k 442093330 ≠ iter k 3978839969 ∧
    iter k 7073853202 ≠ iter k 63664678817 ∧
    iter k 14150561554 ≠ iter k 127355053985 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2998
