set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1939.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1939, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1939 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1939.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1939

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










/-- Cell 0 at j = 1939: u = 0 + 1939*2 = 3878, B = 2233810, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 2233810 = 1 ∧ iter 91 20104289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2233810 ↔ P 20104289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 251588. -/
theorem cell0_meet : iter 19 2233810 = iter 19 20104289 := by
  decide +kernel
/-- Cell 1 at j = 1939: u = 1 + 1939*4 = 7757, B = 4468114, arrivals 130/119. -/
theorem cell1_arrivals :
    iter 130 4468114 = 1 ∧ iter 119 40213025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4468114 ↔ P 40213025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4468114 ≠ iter k 40213025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1939: u = 7 + 1939*8 = 15519, B = 8939026, arrivals 82/250. -/
theorem cell2_arrivals :
    iter 82 8939026 = 1 ∧ iter 250 80451233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8939026 ↔ P 80451233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 249, value 2. -/
theorem cell2_meet : iter 249 8939026 = iter 249 80451233 := by
  decide +kernel
/-- Cell 3 at j = 1939: u = 11 + 1939*16 = 31035, B = 17876242, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 17876242 = 1 ∧ iter 140 160886177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17876242 ↔ P 160886177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 340139. -/
theorem cell3_meet : iter 39 17876242 = iter 39 160886177 := by
  decide +kernel
/-- Cell 4 at j = 1939: u = 19 + 1939*32 = 62067, B = 35750674, arrivals 114/187. -/
theorem cell4_arrivals :
    iter 114 35750674 = 1 ∧ iter 187 321756065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35750674 ↔ P 321756065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35750674 ≠ iter k 321756065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1939: u = 3 + 1939*64 = 124099, B = 71481106, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 71481106 = 1 ∧ iter 85 643329953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71481106 ↔ P 643329953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 533. -/
theorem cell5_meet : iter 63 71481106 = iter 63 643329953 := by
  decide +kernel
/-- Cell 6 at j = 1939: u = 99 + 1939*128 = 248291, B = 143015698, arrivals 189/86. -/
theorem cell6_arrivals :
    iter 189 143015698 = 1 ∧ iter 86 1287141281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143015698 ↔ P 1287141281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 143015698 ≠ iter k 1287141281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1939: u = 35 + 1939*256 = 496419, B = 285937426, arrivals 198/198. -/
theorem cell7_arrivals :
    iter 198 285937426 = 1 ∧ iter 198 2573436833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285937426 ↔ P 2573436833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 96612851. -/
theorem cell7_meet : iter 19 285937426 = iter 19 2573436833 := by
  decide +kernel
/-- Cell 8 at j = 1939: u = 419 + 1939*512 = 993187, B = 572075794, arrivals 88/91. -/
theorem cell8_arrivals :
    iter 88 572075794 = 1 ∧ iter 91 5148682145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572075794 ↔ P 5148682145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 572075794 ≠ iter k 5148682145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1939: u = 675 + 1939*1024 = 1986211, B = 1144057618, arrivals 165/165. -/
theorem cell9_arrivals :
    iter 165 1144057618 = 1 ∧ iter 165 10296518561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144057618 ↔ P 10296518561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 90, value 8201. -/
theorem cell9_meet : iter 90 1144057618 = iter 90 10296518561 := by
  decide +kernel
/-- Cell 10 at j = 1939: u = 163 + 1939*2048 = 3971235, B = 2287431442, arrivals 166/174. -/
theorem cell10_arrivals :
    iter 166 2287431442 = 1 ∧ iter 174 20586882977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2287431442 ↔ P 20586882977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2287431442 = iter 173 20586882977 := by
  decide +kernel
/-- Cell 11 at j = 1939: u = 1187 + 1939*4096 = 7943331, B = 4575358738, arrivals 91/221. -/
theorem cell11_arrivals :
    iter 91 4575358738 = 1 ∧ iter 221 41178228641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4575358738 ↔ P 41178228641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 220, value 2. -/
theorem cell11_meet : iter 220 4575358738 = iter 220 41178228641 := by
  decide +kernel
/-- Cell 12 at j = 1939: u = 7331 + 1939*8192 = 15891619, B = 9153572626, arrivals 92/168. -/
theorem cell12_arrivals :
    iter 92 9153572626 = 1 ∧ iter 168 82382153633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9153572626 ↔ P 82382153633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 9153572626 = iter 167 82382153633 := by
  decide +kernel
/-- Cell 13 at j = 1939: u = 3235 + 1939*16384 = 31771811, B = 18300563218, arrivals 204/280. -/
theorem cell13_arrivals :
    iter 204 18300563218 = 1 ∧ iter 280 164705068961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18300563218 ↔ P 164705068961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 279, value 2. -/
theorem cell13_meet : iter 279 18300563218 = iter 279 164705068961 := by
  decide +kernel
/-- Cell 14 at j = 1939: u = 11427 + 1939*32768 = 63548579, B = 36603981586, arrivals 170/262. -/
theorem cell14_arrivals :
    iter 170 36603981586 = 1 ∧ iter 262 329435834273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36603981586 ↔ P 329435834273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 261, value 2. -/
theorem cell14_meet : iter 261 36603981586 = iter 261 329435834273 := by
  decide +kernel
/-- Cell 16 at j = 1939: u = 27811 + 1939*131072 = 254176419, B = 146405617426, arrivals 264/237. -/
theorem cell16_arrivals :
    iter 264 146405617426 = 1 ∧ iter 237 1317650556833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146405617426 ↔ P 1317650556833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 146405617426 ≠ iter k 1317650556833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1939: u = 224419 + 1939*262144 = 508521635, B = 292908461842, arrivals 135/181. -/
theorem cell17_arrivals :
    iter 135 292908461842 = 1 ∧ iter 181 2636176156577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292908461842 ↔ P 2636176156577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 292908461842 = iter 180 2636176156577 := by
  decide +kernel
/-- Cell 18 at j = 1939: u = 93347 + 1939*524288 = 1016687779, B = 585612160786, arrivals 98/220. -/
theorem cell18_arrivals :
    iter 98 585612160786 = 1 ∧ iter 220 5270509447073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585612160786 ↔ P 5270509447073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 585612160786 = iter 219 5270509447073 := by
  decide +kernel
/-- Cell 28 at j = 1939: u = 409824419 + 1939*452984832 = 878747413667, B = 506158510272274, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 506158510272274 = 1 ∧ iter 187 4555426592450465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506158510272274 ↔ P 4555426592450465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 172, value 38. -/
theorem cell28_meet : iter 172 506158510272274 = iter 172 4555426592450465 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1939: [1, 4, 6, 8, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4468114 ≠ iter k 40213025 ∧
    iter k 35750674 ≠ iter k 321756065 ∧
    iter k 143015698 ≠ iter k 1287141281 ∧
    iter k 572075794 ≠ iter k 5148682145 ∧
    iter k 146405617426 ≠ iter k 1317650556833 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1939
