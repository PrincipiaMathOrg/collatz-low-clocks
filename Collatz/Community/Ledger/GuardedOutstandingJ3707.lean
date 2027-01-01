set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3707.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3707, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3707 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3707.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3707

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










/-- Cell 0 at j = 3707: u = 0 + 3707*2 = 7414, B = 4270546, arrivals 68/103. -/
theorem cell0_arrivals :
    iter 68 4270546 = 1 ∧ iter 103 38434913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4270546 ↔ P 38434913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4270546 ≠ iter k 38434913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3707: u = 1 + 3707*4 = 14829, B = 8541586, arrivals 85/104. -/
theorem cell1_arrivals :
    iter 85 8541586 = 1 ∧ iter 104 76874273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8541586 ↔ P 76874273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8541586 ≠ iter k 76874273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3707: u = 7 + 3707*8 = 29663, B = 17085970, arrivals 102/170. -/
theorem cell2_arrivals :
    iter 102 17085970 = 1 ∧ iter 170 153773729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17085970 ↔ P 153773729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 17085970 = iter 169 153773729 := by
  decide +kernel
/-- Cell 3 at j = 3707: u = 11 + 3707*16 = 59323, B = 34170130, arrivals 141/160. -/
theorem cell3_arrivals :
    iter 141 34170130 = 1 ∧ iter 160 307531169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34170130 ↔ P 307531169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34170130 ≠ iter k 307531169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3707: u = 19 + 3707*32 = 118643, B = 68338450, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 68338450 = 1 ∧ iter 172 615046049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68338450 ↔ P 615046049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 260354. -/
theorem cell4_meet : iter 54 68338450 = iter 54 615046049 := by
  decide +kernel
/-- Cell 5 at j = 3707: u = 3 + 3707*64 = 237251, B = 136656658, arrivals 181/124. -/
theorem cell5_arrivals :
    iter 181 136656658 = 1 ∧ iter 124 1229909921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136656658 ↔ P 1229909921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136656658 ≠ iter k 1229909921 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3707: u = 99 + 3707*128 = 474595, B = 273366802, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 273366802 = 1 ∧ iter 163 2460301217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273366802 ↔ P 2460301217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 3291527. -/
theorem cell6_meet : iter 46 273366802 = iter 46 2460301217 := by
  decide +kernel
/-- Cell 7 at j = 3707: u = 35 + 3707*256 = 949027, B = 546639634, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 546639634 = 1 ∧ iter 159 4919756705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546639634 ↔ P 4919756705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 415573193. -/
theorem cell7_meet : iter 21 546639634 = iter 21 4919756705 := by
  decide +kernel
/-- Cell 8 at j = 3707: u = 419 + 3707*512 = 1898403, B = 1093480210, arrivals 165/111. -/
theorem cell8_arrivals :
    iter 165 1093480210 = 1 ∧ iter 111 9841321889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093480210 ↔ P 9841321889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1093480210 = iter 164 9841321889 := by
  decide +kernel
/-- Cell 9 at j = 3707: u = 675 + 3707*1024 = 3796643, B = 2186866450, arrivals 77/161. -/
theorem cell9_arrivals :
    iter 77 2186866450 = 1 ∧ iter 161 19681798049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2186866450 ↔ P 19681798049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 2186866450 = iter 160 19681798049 := by
  decide +kernel
/-- Cell 10 at j = 3707: u = 163 + 3707*2048 = 7592099, B = 4373049106, arrivals 148/110. -/
theorem cell10_arrivals :
    iter 148 4373049106 = 1 ∧ iter 110 39357441953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4373049106 ↔ P 39357441953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4373049106 = iter 147 39357441953 := by
  decide +kernel
/-- Cell 11 at j = 3707: u = 1187 + 3707*4096 = 15185059, B = 8746594066, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8746594066 = 1 ∧ iter 149 78719346593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8746594066 ↔ P 78719346593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 175327154. -/
theorem cell11_meet : iter 31 8746594066 = iter 31 78719346593 := by
  decide +kernel
/-- Cell 12 at j = 3707: u = 7331 + 3707*8192 = 30375075, B = 17496043282, arrivals 196/196. -/
theorem cell12_arrivals :
    iter 196 17496043282 = 1 ∧ iter 196 157464389537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17496043282 ↔ P 157464389537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 236997596. -/
theorem cell12_meet : iter 49 17496043282 = iter 49 157464389537 := by
  decide +kernel
/-- Cell 13 at j = 3707: u = 3235 + 3707*16384 = 60738723, B = 34985504530, arrivals 227/165. -/
theorem cell13_arrivals :
    iter 227 34985504530 = 1 ∧ iter 165 314869540769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34985504530 ↔ P 314869540769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 34985504530 = iter 226 314869540769 := by
  decide +kernel
/-- Cell 14 at j = 3707: u = 11427 + 3707*32768 = 121482403, B = 69973864210, arrivals 114/171. -/
theorem cell14_arrivals :
    iter 114 69973864210 = 1 ∧ iter 171 629764777889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69973864210 ↔ P 629764777889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69973864210 ≠ iter k 629764777889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3707: u = 27811 + 3707*131072 = 485911715, B = 279885147922, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 279885147922 = 1 ∧ iter 154 2518966331297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279885147922 ↔ P 2518966331297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 554108780. -/
theorem cell16_meet : iter 28 279885147922 = iter 28 2518966331297 := by
  decide +kernel
/-- Cell 17 at j = 3707: u = 224419 + 3707*262144 = 971992227, B = 559867522834, arrivals 185/220. -/
theorem cell17_arrivals :
    iter 185 559867522834 = 1 ∧ iter 220 5038807705505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559867522834 ↔ P 5038807705505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 559867522834 ≠ iter k 5038807705505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3707: u = 93347 + 3707*524288 = 1943628963, B = 1119530282770, arrivals 102/102. -/
theorem cell18_arrivals :
    iter 102 1119530282770 = 1 ∧ iter 102 10075772544929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119530282770 ↔ P 10075772544929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 38567. -/
theorem cell18_meet : iter 66 1119530282770 = iter 66 10075772544929 := by
  decide +kernel
/-- Cell 28 at j = 3707: u = 409824419 + 3707*452984832 = 1679624596643, B = 967463767666450, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 967463767666450 = 1 ∧ iter 226 8707173908998049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967463767666450 ↔ P 8707173908998049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 153574846040. -/
theorem cell28_meet : iter 57 967463767666450 = iter 57 8707173908998049 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3707: [0, 1, 3, 5, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4270546 ≠ iter k 38434913 ∧
    iter k 8541586 ≠ iter k 76874273 ∧
    iter k 34170130 ≠ iter k 307531169 ∧
    iter k 136656658 ≠ iter k 1229909921 ∧
    iter k 69973864210 ≠ iter k 629764777889 ∧
    iter k 559867522834 ≠ iter k 5038807705505 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3707
