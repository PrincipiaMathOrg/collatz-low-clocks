set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1258.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1258, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1258 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1258.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1258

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










/-- Cell 0 at j = 1258: u = 0 + 1258*2 = 2516, B = 1449298, arrivals 119/138. -/
theorem cell0_arrivals :
    iter 119 1449298 = 1 ∧ iter 138 13043681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1449298 ↔ P 13043681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1449298 ≠ iter k 13043681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1258: u = 1 + 1258*4 = 5033, B = 2899090, arrivals 74/139. -/
theorem cell1_arrivals :
    iter 74 2899090 = 1 ∧ iter 139 26091809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2899090 ↔ P 26091809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2899090 ≠ iter k 26091809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1258: u = 7 + 1258*8 = 10071, B = 5800978, arrivals 83/121. -/
theorem cell2_arrivals :
    iter 83 5800978 = 1 ∧ iter 121 52208801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5800978 ↔ P 52208801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 5800978 = iter 120 52208801 := by
  decide +kernel
/-- Cell 3 at j = 1258: u = 11 + 1258*16 = 20139, B = 11600146, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 11600146 = 1 ∧ iter 114 104401313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11600146 ↔ P 104401313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 20693. -/
theorem cell3_meet : iter 44 11600146 = iter 44 104401313 := by
  decide +kernel
/-- Cell 4 at j = 1258: u = 19 + 1258*32 = 40275, B = 23198482, arrivals 85/142. -/
theorem cell4_arrivals :
    iter 85 23198482 = 1 ∧ iter 142 208786337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23198482 ↔ P 208786337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23198482 ≠ iter k 208786337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1258: u = 3 + 1258*64 = 80515, B = 46376722, arrivals 78/124. -/
theorem cell5_arrivals :
    iter 78 46376722 = 1 ∧ iter 124 417390497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46376722 ↔ P 417390497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 46376722 = iter 123 417390497 := by
  decide +kernel
/-- Cell 6 at j = 1258: u = 99 + 1258*128 = 161123, B = 92806930, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 92806930 = 1 ∧ iter 106 835262369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92806930 ↔ P 835262369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 11759141. -/
theorem cell6_meet : iter 22 92806930 = iter 22 835262369 := by
  decide +kernel
/-- Cell 7 at j = 1258: u = 35 + 1258*256 = 322083, B = 185519890, arrivals 229/126. -/
theorem cell7_arrivals :
    iter 229 185519890 = 1 ∧ iter 126 1669679009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185519890 ↔ P 1669679009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 185519890 ≠ iter k 1669679009 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1258: u = 419 + 1258*512 = 644515, B = 371240722, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 371240722 = 1 ∧ iter 108 3341166497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371240722 ↔ P 3341166497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 94076417. -/
theorem cell8_meet : iter 21 371240722 = iter 21 3341166497 := by
  decide +kernel
/-- Cell 9 at j = 1258: u = 675 + 1258*1024 = 1288867, B = 742387474, arrivals 212/109. -/
theorem cell9_arrivals :
    iter 212 742387474 = 1 ∧ iter 109 6681487265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742387474 ↔ P 6681487265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 742387474 ≠ iter k 6681487265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1258: u = 163 + 1258*2048 = 2576547, B = 1484091154, arrivals 148/232. -/
theorem cell10_arrivals :
    iter 148 1484091154 = 1 ∧ iter 232 13356820385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1484091154 ↔ P 13356820385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 1484091154 = iter 231 13356820385 := by
  decide +kernel
/-- Cell 11 at j = 1258: u = 1187 + 1258*4096 = 5153955, B = 2968678162, arrivals 233/179. -/
theorem cell11_arrivals :
    iter 233 2968678162 = 1 ∧ iter 179 26718103457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2968678162 ↔ P 26718103457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 2968678162 = iter 232 26718103457 := by
  decide +kernel
/-- Cell 12 at j = 1258: u = 7331 + 1258*8192 = 10312867, B = 5940211474, arrivals 142/131. -/
theorem cell12_arrivals :
    iter 142 5940211474 = 1 ∧ iter 131 53461903265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5940211474 ↔ P 53461903265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5940211474 ≠ iter k 53461903265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1258: u = 3235 + 1258*16384 = 20614307, B = 11873840914, arrivals 94/162. -/
theorem cell13_arrivals :
    iter 94 11873840914 = 1 ∧ iter 162 106864568225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11873840914 ↔ P 106864568225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 11873840914 = iter 161 106864568225 := by
  decide +kernel
/-- Cell 14 at j = 1258: u = 11427 + 1258*32768 = 41233571, B = 23750536978, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 23750536978 = 1 ∧ iter 190 213754832801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23750536978 ↔ P 213754832801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 1985924. -/
theorem cell14_meet : iter 50 23750536978 = iter 50 213754832801 := by
  decide +kernel
/-- Cell 16 at j = 1258: u = 27811 + 1258*131072 = 164916387, B = 94991838994, arrivals 173/165. -/
theorem cell16_arrivals :
    iter 173 94991838994 = 1 ∧ iter 165 854926550945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94991838994 ↔ P 854926550945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 94991838994 = iter 172 854926550945 := by
  decide +kernel
/-- Cell 17 at j = 1258: u = 224419 + 1258*262144 = 330001571, B = 190080904978, arrivals 117/304. -/
theorem cell17_arrivals :
    iter 117 190080904978 = 1 ∧ iter 304 1710728144801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190080904978 ↔ P 1710728144801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 190080904978 ≠ iter k 1710728144801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1258: u = 93347 + 1258*524288 = 659647651, B = 379957047058, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 379957047058 = 1 ∧ iter 137 3419613423521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379957047058 ↔ P 3419613423521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 680069. -/
theorem cell18_meet : iter 92 379957047058 = iter 92 3419613423521 := by
  decide +kernel
/-- Cell 28 at j = 1258: u = 409824419 + 1258*452984832 = 570264743075, B = 328472492011282, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 328472492011282 = 1 ∧ iter 172 2956252428101537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328472492011282 ↔ P 2956252428101537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 117, value 114959. -/
theorem cell28_meet : iter 117 328472492011282 = iter 117 2956252428101537 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1258: [0, 1, 4, 7, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1449298 ≠ iter k 13043681 ∧
    iter k 2899090 ≠ iter k 26091809 ∧
    iter k 23198482 ≠ iter k 208786337 ∧
    iter k 185519890 ≠ iter k 1669679009 ∧
    iter k 742387474 ≠ iter k 6681487265 ∧
    iter k 5940211474 ≠ iter k 53461903265 ∧
    iter k 190080904978 ≠ iter k 1710728144801 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1258
