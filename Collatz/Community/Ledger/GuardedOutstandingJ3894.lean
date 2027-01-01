set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3894.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3894, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3894 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3894.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3894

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










/-- Cell 0 at j = 3894: u = 0 + 3894*2 = 7788, B = 4485970, arrivals 138/76. -/
theorem cell0_arrivals :
    iter 138 4485970 = 1 ∧ iter 76 40373729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4485970 ↔ P 40373729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4485970 = iter 137 40373729 := by
  decide +kernel
/-- Cell 1 at j = 3894: u = 1 + 3894*4 = 15577, B = 8972434, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 8972434 = 1 ∧ iter 77 80751905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8972434 ↔ P 80751905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 96032. -/
theorem cell1_meet : iter 43 8972434 = iter 43 80751905 := by
  decide +kernel
/-- Cell 2 at j = 3894: u = 7 + 3894*8 = 31159, B = 17947666, arrivals 167/162. -/
theorem cell2_arrivals :
    iter 167 17947666 = 1 ∧ iter 162 161528993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17947666 ↔ P 161528993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17947666 ≠ iter k 161528993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3894: u = 11 + 3894*16 = 62315, B = 35893522, arrivals 141/160. -/
theorem cell3_arrivals :
    iter 141 35893522 = 1 ∧ iter 160 323041697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35893522 ↔ P 323041697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35893522 ≠ iter k 323041697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3894: u = 19 + 3894*32 = 124627, B = 71785234, arrivals 104/161. -/
theorem cell4_arrivals :
    iter 104 71785234 = 1 ∧ iter 161 646067105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71785234 ↔ P 646067105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71785234 ≠ iter k 646067105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3894: u = 3 + 3894*64 = 249219, B = 143550226, arrivals 151/116. -/
theorem cell5_arrivals :
    iter 151 143550226 = 1 ∧ iter 116 1291952033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143550226 ↔ P 1291952033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 143550226 ≠ iter k 1291952033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3894: u = 99 + 3894*128 = 498531, B = 287153938, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 287153938 = 1 ∧ iter 190 2584385441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287153938 ↔ P 2584385441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 84112931. -/
theorem cell6_meet : iter 62 287153938 = iter 62 2584385441 := by
  decide +kernel
/-- Cell 7 at j = 3894: u = 35 + 3894*256 = 996899, B = 574213906, arrivals 167/145. -/
theorem cell7_arrivals :
    iter 167 574213906 = 1 ∧ iter 145 5167925153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574213906 ↔ P 5167925153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 574213906 = iter 166 5167925153 := by
  decide +kernel
/-- Cell 8 at j = 3894: u = 419 + 3894*512 = 1994147, B = 1148628754, arrivals 238/173. -/
theorem cell8_arrivals :
    iter 238 1148628754 = 1 ∧ iter 173 10337658785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148628754 ↔ P 10337658785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1148628754 ≠ iter k 10337658785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3894: u = 675 + 3894*1024 = 3988131, B = 2297163538, arrivals 174/85. -/
theorem cell9_arrivals :
    iter 174 2297163538 = 1 ∧ iter 85 20674471841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2297163538 ↔ P 20674471841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2297163538 ≠ iter k 20674471841 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3894: u = 163 + 3894*2048 = 7975075, B = 4593643282, arrivals 121/186. -/
theorem cell10_arrivals :
    iter 121 4593643282 = 1 ∧ iter 186 41342789537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4593643282 ↔ P 41342789537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4593643282 ≠ iter k 41342789537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3894: u = 1187 + 3894*4096 = 15951011, B = 9187782418, arrivals 111/214. -/
theorem cell11_arrivals :
    iter 111 9187782418 = 1 ∧ iter 214 82690041761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9187782418 ↔ P 82690041761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9187782418 ≠ iter k 82690041761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3894: u = 7331 + 3894*8192 = 31906979, B = 18378419986, arrivals 215/177. -/
theorem cell12_arrivals :
    iter 215 18378419986 = 1 ∧ iter 177 165405779873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18378419986 ↔ P 165405779873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 18378419986 = iter 214 165405779873 := by
  decide +kernel
/-- Cell 13 at j = 3894: u = 3235 + 3894*16384 = 63802531, B = 36750257938, arrivals 189/205. -/
theorem cell13_arrivals :
    iter 189 36750257938 = 1 ∧ iter 205 330752321441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36750257938 ↔ P 330752321441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 36750257938 = iter 204 330752321441 := by
  decide +kernel
/-- Cell 14 at j = 3894: u = 11427 + 3894*32768 = 127610019, B = 73503371026, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 73503371026 = 1 ∧ iter 174 661530339233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73503371026 ↔ P 661530339233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 5348. -/
theorem cell14_meet : iter 141 73503371026 = iter 141 661530339233 := by
  decide +kernel
/-- Cell 16 at j = 3894: u = 27811 + 3894*131072 = 510422179, B = 294003175186, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 294003175186 = 1 ∧ iter 176 2646028576673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294003175186 ↔ P 2646028576673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 491112497. -/
theorem cell16_meet : iter 33 294003175186 = iter 33 2646028576673 := by
  decide +kernel
/-- Cell 17 at j = 3894: u = 224419 + 3894*262144 = 1021013155, B = 588103577362, arrivals 117/177. -/
theorem cell17_arrivals :
    iter 117 588103577362 = 1 ∧ iter 177 5292932196257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588103577362 ↔ P 5292932196257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 588103577362 = iter 176 5292932196257 := by
  decide +kernel
/-- Cell 18 at j = 3894: u = 93347 + 3894*524288 = 2041670819, B = 1176002391826, arrivals 118/194. -/
theorem cell18_arrivals :
    iter 118 1176002391826 = 1 ∧ iter 194 10584021526433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176002391826 ↔ P 10584021526433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1176002391826 = iter 193 10584021526433 := by
  decide +kernel
/-- Cell 28 at j = 3894: u = 409824419 + 3894*452984832 = 1764332760227, B = 1016255669890834, arrivals 188/394. -/
theorem cell28_arrivals :
    iter 188 1016255669890834 = 1 ∧ iter 394 9146301029017505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016255669890834 ↔ P 9146301029017505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 393, value 2. -/
theorem cell28_meet : iter 393 1016255669890834 = iter 393 9146301029017505 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3894: [2, 3, 4, 5, 8, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17947666 ≠ iter k 161528993 ∧
    iter k 35893522 ≠ iter k 323041697 ∧
    iter k 71785234 ≠ iter k 646067105 ∧
    iter k 143550226 ≠ iter k 1291952033 ∧
    iter k 1148628754 ≠ iter k 10337658785 ∧
    iter k 2297163538 ≠ iter k 20674471841 ∧
    iter k 4593643282 ≠ iter k 41342789537 ∧
    iter k 9187782418 ≠ iter k 82690041761 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3894
