set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3332.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3332, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3332 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3332.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3332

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










/-- Cell 0 at j = 3332: u = 0 + 3332*2 = 6664, B = 3838546, arrivals 68/114. -/
theorem cell0_arrivals :
    iter 68 3838546 = 1 ∧ iter 114 34546913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3838546 ↔ P 34546913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 3838546 = iter 113 34546913 := by
  decide +kernel
/-- Cell 1 at j = 3332: u = 1 + 3332*4 = 13329, B = 7677586, arrivals 69/137. -/
theorem cell1_arrivals :
    iter 69 7677586 = 1 ∧ iter 137 69098273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7677586 ↔ P 69098273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 7677586 = iter 136 69098273 := by
  decide +kernel
/-- Cell 2 at j = 3332: u = 7 + 3332*8 = 26663, B = 15357970, arrivals 227/54. -/
theorem cell2_arrivals :
    iter 227 15357970 = 1 ∧ iter 54 138221729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15357970 ↔ P 138221729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15357970 ≠ iter k 138221729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3332: u = 11 + 3332*16 = 53323, B = 30714130, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 30714130 = 1 ∧ iter 163 276427169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30714130 ↔ P 276427169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 986186. -/
theorem cell3_meet : iter 43 30714130 = iter 43 276427169 := by
  decide +kernel
/-- Cell 4 at j = 3332: u = 19 + 3332*32 = 106643, B = 61426450, arrivals 156/88. -/
theorem cell4_arrivals :
    iter 156 61426450 = 1 ∧ iter 88 552838049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61426450 ↔ P 552838049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 61426450 = iter 155 552838049 := by
  decide +kernel
/-- Cell 5 at j = 3332: u = 3 + 3332*64 = 213251, B = 122832658, arrivals 165/81. -/
theorem cell5_arrivals :
    iter 165 122832658 = 1 ∧ iter 81 1105493921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122832658 ↔ P 1105493921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 122832658 = iter 164 1105493921 := by
  decide +kernel
/-- Cell 6 at j = 3332: u = 99 + 3332*128 = 426595, B = 245718802, arrivals 166/231. -/
theorem cell6_arrivals :
    iter 166 245718802 = 1 ∧ iter 231 2211469217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245718802 ↔ P 2211469217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 245718802 ≠ iter k 2211469217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3332: u = 35 + 3332*256 = 853027, B = 491343634, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 491343634 = 1 ∧ iter 167 4422092705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491343634 ↔ P 4422092705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49189844. -/
theorem cell7_meet : iter 16 491343634 = iter 16 4422092705 := by
  decide +kernel
/-- Cell 8 at j = 3332: u = 419 + 3332*512 = 1706403, B = 982888210, arrivals 233/149. -/
theorem cell8_arrivals :
    iter 233 982888210 = 1 ∧ iter 149 8845993889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982888210 ↔ P 8845993889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 232, value 2. -/
theorem cell8_meet : iter 232 982888210 = iter 232 8845993889 := by
  decide +kernel
/-- Cell 9 at j = 3332: u = 675 + 3332*1024 = 3412643, B = 1965682450, arrivals 145/188. -/
theorem cell9_arrivals :
    iter 145 1965682450 = 1 ∧ iter 188 17691142049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1965682450 ↔ P 17691142049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1965682450 ≠ iter k 17691142049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3332: u = 163 + 3332*2048 = 6824099, B = 3930681106, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 3930681106 = 1 ∧ iter 162 35376129953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3930681106 ↔ P 35376129953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 37523. -/
theorem cell10_meet : iter 88 3930681106 = iter 88 35376129953 := by
  decide +kernel
/-- Cell 11 at j = 3332: u = 1187 + 3332*4096 = 13649059, B = 7861858066, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7861858066 = 1 ∧ iter 190 70756722593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7861858066 ↔ P 70756722593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 280164359. -/
theorem cell11_meet : iter 27 7861858066 = iter 27 70756722593 := by
  decide +kernel
/-- Cell 12 at j = 3332: u = 7331 + 3332*8192 = 27303075, B = 15726571282, arrivals 145/191. -/
theorem cell12_arrivals :
    iter 145 15726571282 = 1 ∧ iter 191 141539141537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15726571282 ↔ P 141539141537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15726571282 = iter 190 141539141537 := by
  decide +kernel
/-- Cell 13 at j = 3332: u = 3235 + 3332*16384 = 54594723, B = 31446560530, arrivals 257/257. -/
theorem cell13_arrivals :
    iter 257 31446560530 = 1 ∧ iter 257 283019044769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31446560530 ↔ P 283019044769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 398894834. -/
theorem cell13_meet : iter 38 31446560530 = iter 38 283019044769 := by
  decide +kernel
/-- Cell 14 at j = 3332: u = 11427 + 3332*32768 = 109194403, B = 62895976210, arrivals 258/147. -/
theorem cell14_arrivals :
    iter 258 62895976210 = 1 ∧ iter 147 566063785889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62895976210 ↔ P 566063785889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62895976210 ≠ iter k 566063785889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3332: u = 27811 + 3332*131072 = 436759715, B = 251573595922, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 251573595922 = 1 ∧ iter 195 2264162363297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251573595922 ↔ P 2264162363297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 101, value 2639. -/
theorem cell16_meet : iter 101 251573595922 = iter 101 2264162363297 := by
  decide +kernel
/-- Cell 17 at j = 3332: u = 224419 + 3332*262144 = 873688227, B = 503244418834, arrivals 242/169. -/
theorem cell17_arrivals :
    iter 242 503244418834 = 1 ∧ iter 169 4529199769505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503244418834 ↔ P 4529199769505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 503244418834 ≠ iter k 4529199769505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3332: u = 93347 + 3332*524288 = 1747020963, B = 1006284074770, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 1006284074770 = 1 ∧ iter 170 9056556672929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006284074770 ↔ P 9056556672929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 335. -/
theorem cell18_meet : iter 125 1006284074770 = iter 125 9056556672929 := by
  decide +kernel
/-- Cell 28 at j = 3332: u = 409824419 + 3332*452984832 = 1509755284643, B = 869619043954450, arrivals 229/202. -/
theorem cell28_arrivals :
    iter 229 869619043954450 = 1 ∧ iter 202 7826571395590049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869619043954450 ↔ P 7826571395590049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 869619043954450 ≠ iter k 7826571395590049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3332: [2, 6, 9, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15357970 ≠ iter k 138221729 ∧
    iter k 245718802 ≠ iter k 2211469217 ∧
    iter k 1965682450 ≠ iter k 17691142049 ∧
    iter k 62895976210 ≠ iter k 566063785889 ∧
    iter k 503244418834 ≠ iter k 4529199769505 ∧
    iter k 869619043954450 ≠ iter k 7826571395590049 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3332
