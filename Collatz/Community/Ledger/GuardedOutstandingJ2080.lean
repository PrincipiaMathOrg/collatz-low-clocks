set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2080.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2080, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2080 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2080.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2080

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










/-- Cell 0 at j = 2080: u = 0 + 2080*2 = 4160, B = 2396242, arrivals 80/145. -/
theorem cell0_arrivals :
    iter 80 2396242 = 1 ∧ iter 145 21566177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2396242 ↔ P 21566177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2396242 ≠ iter k 21566177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2080: u = 1 + 2080*4 = 8321, B = 4792978, arrivals 127/89. -/
theorem cell1_arrivals :
    iter 127 4792978 = 1 ∧ iter 89 43136801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4792978 ↔ P 43136801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4792978 = iter 126 43136801 := by
  decide +kernel
/-- Cell 2 at j = 2080: u = 7 + 2080*8 = 16647, B = 9588754, arrivals 82/147. -/
theorem cell2_arrivals :
    iter 82 9588754 = 1 ∧ iter 147 86298785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9588754 ↔ P 86298785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9588754 ≠ iter k 86298785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2080: u = 11 + 2080*16 = 33291, B = 19175698, arrivals 148/240. -/
theorem cell3_arrivals :
    iter 148 19175698 = 1 ∧ iter 240 172581281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19175698 ↔ P 172581281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 239, value 2. -/
theorem cell3_meet : iter 239 19175698 = iter 239 172581281 := by
  decide +kernel
/-- Cell 4 at j = 2080: u = 19 + 2080*32 = 66579, B = 38349586, arrivals 168/195. -/
theorem cell4_arrivals :
    iter 168 38349586 = 1 ∧ iter 195 345146273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38349586 ↔ P 345146273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38349586 ≠ iter k 345146273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2080: u = 3 + 2080*64 = 133123, B = 76678930, arrivals 177/177. -/
theorem cell5_arrivals :
    iter 177 76678930 = 1 ∧ iter 177 690110369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76678930 ↔ P 690110369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 19431272. -/
theorem cell5_meet : iter 21 76678930 = iter 21 690110369 := by
  decide +kernel
/-- Cell 6 at j = 2080: u = 99 + 2080*128 = 266339, B = 153411346, arrivals 224/170. -/
theorem cell6_arrivals :
    iter 224 153411346 = 1 ∧ iter 170 1380702113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153411346 ↔ P 1380702113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 223, value 2. -/
theorem cell6_meet : iter 223 153411346 = iter 223 1380702113 := by
  decide +kernel
/-- Cell 7 at j = 2080: u = 35 + 2080*256 = 532515, B = 306728722, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 306728722 = 1 ∧ iter 76 2760558497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306728722 ↔ P 2760558497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30707507. -/
theorem cell7_meet : iter 16 306728722 = iter 16 2760558497 := by
  decide +kernel
/-- Cell 8 at j = 2080: u = 419 + 2080*512 = 1065379, B = 613658386, arrivals 199/199. -/
theorem cell8_arrivals :
    iter 199 613658386 = 1 ∧ iter 199 5522925473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613658386 ↔ P 5522925473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 46076348. -/
theorem cell8_meet : iter 18 613658386 = iter 18 5522925473 := by
  decide +kernel
/-- Cell 9 at j = 2080: u = 675 + 2080*1024 = 2130595, B = 1227222802, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1227222802 = 1 ∧ iter 162 11045005217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227222802 ↔ P 11045005217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 547283. -/
theorem cell9_meet : iter 46 1227222802 = iter 46 11045005217 := by
  decide +kernel
/-- Cell 10 at j = 2080: u = 163 + 2080*2048 = 4260003, B = 2453761810, arrivals 74/174. -/
theorem cell10_arrivals :
    iter 74 2453761810 = 1 ∧ iter 174 22083856289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2453761810 ↔ P 22083856289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2453761810 = iter 173 22083856289 := by
  decide +kernel
/-- Cell 11 at j = 2080: u = 1187 + 2080*4096 = 8520867, B = 4908019474, arrivals 202/110. -/
theorem cell11_arrivals :
    iter 202 4908019474 = 1 ∧ iter 110 44172175265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4908019474 ↔ P 44172175265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4908019474 = iter 201 44172175265 := by
  decide +kernel
/-- Cell 12 at j = 2080: u = 7331 + 2080*8192 = 17046691, B = 9818894098, arrivals 92/184. -/
theorem cell12_arrivals :
    iter 92 9818894098 = 1 ∧ iter 184 88370046881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9818894098 ↔ P 88370046881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 9818894098 = iter 183 88370046881 := by
  decide +kernel
/-- Cell 13 at j = 2080: u = 3235 + 2080*16384 = 34081955, B = 19631206162, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 19631206162 = 1 ∧ iter 177 176680855457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19631206162 ↔ P 176680855457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 119, value 11270. -/
theorem cell13_meet : iter 119 19631206162 = iter 119 176680855457 := by
  decide +kernel
/-- Cell 14 at j = 2080: u = 11427 + 2080*32768 = 68168867, B = 39265267474, arrivals 205/232. -/
theorem cell14_arrivals :
    iter 205 39265267474 = 1 ∧ iter 232 353387407265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39265267474 ↔ P 353387407265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39265267474 ≠ iter k 353387407265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2080: u = 27811 + 2080*131072 = 272657571, B = 157050760978, arrivals 207/188. -/
theorem cell16_arrivals :
    iter 207 157050760978 = 1 ∧ iter 188 1413456848801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157050760978 ↔ P 1413456848801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 157050760978 ≠ iter k 1413456848801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2080: u = 224419 + 2080*262144 = 545483939, B = 314198748946, arrivals 170/189. -/
theorem cell17_arrivals :
    iter 170 314198748946 = 1 ∧ iter 189 2827788740513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314198748946 ↔ P 2827788740513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 314198748946 ≠ iter k 2827788740513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2080: u = 93347 + 2080*524288 = 1090612387, B = 628192734994, arrivals 182/274. -/
theorem cell18_arrivals :
    iter 182 628192734994 = 1 ∧ iter 274 5653734614945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628192734994 ↔ P 5653734614945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 273, value 2. -/
theorem cell18_meet : iter 273 628192734994 = iter 273 5653734614945 := by
  decide +kernel
/-- Cell 28 at j = 2080: u = 409824419 + 2080*452984832 = 942618274979, B = 542948126387986, arrivals 260/203. -/
theorem cell28_arrivals :
    iter 260 542948126387986 = 1 ∧ iter 203 4886533137491873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542948126387986 ↔ P 4886533137491873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 542948126387986 ≠ iter k 4886533137491873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2080: [0, 2, 4, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2396242 ≠ iter k 21566177 ∧
    iter k 9588754 ≠ iter k 86298785 ∧
    iter k 38349586 ≠ iter k 345146273 ∧
    iter k 39265267474 ≠ iter k 353387407265 ∧
    iter k 157050760978 ≠ iter k 1413456848801 ∧
    iter k 314198748946 ≠ iter k 2827788740513 ∧
    iter k 542948126387986 ≠ iter k 4886533137491873 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2080
