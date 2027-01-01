set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1143.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1143, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1143 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1143.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1143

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










/-- Cell 0 at j = 1143: u = 0 + 1143*2 = 2286, B = 1316818, arrivals 149/114. -/
theorem cell0_arrivals :
    iter 149 1316818 = 1 ∧ iter 114 11851361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1316818 ↔ P 11851361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1316818 ≠ iter k 11851361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1143: u = 1 + 1143*4 = 4573, B = 2634130, arrivals 85/196. -/
theorem cell1_arrivals :
    iter 85 2634130 = 1 ∧ iter 196 23707169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2634130 ↔ P 23707169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2634130 ≠ iter k 23707169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1143: u = 7 + 1143*8 = 9151, B = 5271058, arrivals 143/105. -/
theorem cell2_arrivals :
    iter 143 5271058 = 1 ∧ iter 105 47439521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5271058 ↔ P 47439521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5271058 = iter 142 47439521 := by
  decide +kernel
/-- Cell 3 at j = 1143: u = 11 + 1143*16 = 18299, B = 10540306, arrivals 125/90. -/
theorem cell3_arrivals :
    iter 125 10540306 = 1 ∧ iter 90 94862753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10540306 ↔ P 94862753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10540306 ≠ iter k 94862753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1143: u = 19 + 1143*32 = 36595, B = 21078802, arrivals 126/102. -/
theorem cell4_arrivals :
    iter 126 21078802 = 1 ∧ iter 102 189709217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21078802 ↔ P 189709217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 21078802 = iter 125 189709217 := by
  decide +kernel
/-- Cell 5 at j = 1143: u = 3 + 1143*64 = 73155, B = 42137362, arrivals 89/192. -/
theorem cell5_arrivals :
    iter 89 42137362 = 1 ∧ iter 192 379236257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42137362 ↔ P 379236257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42137362 ≠ iter k 379236257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1143: u = 99 + 1143*128 = 146403, B = 84328210, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 84328210 = 1 ∧ iter 120 758953889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84328210 ↔ P 758953889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 12020447. -/
theorem cell6_meet : iter 25 84328210 = iter 25 758953889 := by
  decide +kernel
/-- Cell 7 at j = 1143: u = 35 + 1143*256 = 292643, B = 168562450, arrivals 194/129. -/
theorem cell7_arrivals :
    iter 194 168562450 = 1 ∧ iter 129 1517062049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168562450 ↔ P 1517062049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 168562450 ≠ iter k 1517062049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1143: u = 419 + 1143*512 = 585635, B = 337325842, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 337325842 = 1 ∧ iter 92 3035932577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337325842 ↔ P 3035932577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 7123502. -/
theorem cell8_meet : iter 23 337325842 = iter 23 3035932577 := by
  decide +kernel
/-- Cell 9 at j = 1143: u = 675 + 1143*1024 = 1171107, B = 674557714, arrivals 242/242. -/
theorem cell9_arrivals :
    iter 242 674557714 = 1 ∧ iter 242 6071019425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674557714 ↔ P 6071019425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 24038471. -/
theorem cell9_meet : iter 27 674557714 = iter 27 6071019425 := by
  decide +kernel
/-- Cell 10 at j = 1143: u = 163 + 1143*2048 = 2341027, B = 1348431634, arrivals 140/94. -/
theorem cell10_arrivals :
    iter 140 1348431634 = 1 ∧ iter 94 12135884705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1348431634 ↔ P 12135884705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 1348431634 = iter 139 12135884705 := by
  decide +kernel
/-- Cell 11 at j = 1143: u = 1187 + 1143*4096 = 4682915, B = 2697359122, arrivals 198/98. -/
theorem cell11_arrivals :
    iter 198 2697359122 = 1 ∧ iter 98 24276232097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2697359122 ↔ P 24276232097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 2697359122 = iter 197 24276232097 := by
  decide +kernel
/-- Cell 12 at j = 1143: u = 7331 + 1143*8192 = 9370787, B = 5397573394, arrivals 142/218. -/
theorem cell12_arrivals :
    iter 142 5397573394 = 1 ∧ iter 218 48578160545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5397573394 ↔ P 48578160545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 5397573394 = iter 217 48578160545 := by
  decide +kernel
/-- Cell 13 at j = 1143: u = 3235 + 1143*16384 = 18730147, B = 10788564754, arrivals 143/349. -/
theorem cell13_arrivals :
    iter 143 10788564754 = 1 ∧ iter 349 97097082785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10788564754 ↔ P 97097082785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 348, value 2. -/
theorem cell13_meet : iter 348 10788564754 = iter 348 97097082785 := by
  decide +kernel
/-- Cell 14 at j = 1143: u = 11427 + 1143*32768 = 37465251, B = 21579984658, arrivals 98/163. -/
theorem cell14_arrivals :
    iter 98 21579984658 = 1 ∧ iter 163 194219861921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21579984658 ↔ P 194219861921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21579984658 ≠ iter k 194219861921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1143: u = 27811 + 1143*131072 = 149843107, B = 86309629714, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 86309629714 = 1 ∧ iter 203 776786667425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86309629714 ↔ P 776786667425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 125, value 776. -/
theorem cell16_meet : iter 125 86309629714 = iter 125 776786667425 := by
  decide +kernel
/-- Cell 17 at j = 1143: u = 224419 + 1143*262144 = 299855011, B = 172716486418, arrivals 177/223. -/
theorem cell17_arrivals :
    iter 177 172716486418 = 1 ∧ iter 223 1554448377761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172716486418 ↔ P 1554448377761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 172716486418 = iter 222 1554448377761 := by
  decide +kernel
/-- Cell 18 at j = 1143: u = 93347 + 1143*524288 = 599354531, B = 345228209938, arrivals 102/102. -/
theorem cell18_arrivals :
    iter 102 345228209938 = 1 ∧ iter 102 3107053889441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345228209938 ↔ P 3107053889441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 2405549. -/
theorem cell18_meet : iter 52 345228209938 = iter 52 3107053889441 := by
  decide +kernel
/-- Cell 28 at j = 1143: u = 409824419 + 1143*452984832 = 518171487395, B = 298466776739602, arrivals 313/229. -/
theorem cell28_arrivals :
    iter 313 298466776739602 = 1 ∧ iter 229 2686200990656417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298466776739602 ↔ P 2686200990656417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 312, value 2. -/
theorem cell28_meet : iter 312 298466776739602 = iter 312 2686200990656417 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1143: [0, 1, 3, 5, 7, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1316818 ≠ iter k 11851361 ∧
    iter k 2634130 ≠ iter k 23707169 ∧
    iter k 10540306 ≠ iter k 94862753 ∧
    iter k 42137362 ≠ iter k 379236257 ∧
    iter k 168562450 ≠ iter k 1517062049 ∧
    iter k 21579984658 ≠ iter k 194219861921 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1143
