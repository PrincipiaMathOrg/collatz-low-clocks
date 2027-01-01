set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3748.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3748, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3748 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3748.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3748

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










/-- Cell 0 at j = 3748: u = 0 + 3748*2 = 7496, B = 4317778, arrivals 138/130. -/
theorem cell0_arrivals :
    iter 138 4317778 = 1 ∧ iter 130 38860001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4317778 ↔ P 38860001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4317778 = iter 137 38860001 := by
  decide +kernel
/-- Cell 1 at j = 3748: u = 1 + 3748*4 = 14993, B = 8636050, arrivals 50/66. -/
theorem cell1_arrivals :
    iter 50 8636050 = 1 ∧ iter 66 77724449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8636050 ↔ P 77724449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 2. -/
theorem cell1_meet : iter 65 8636050 = iter 65 77724449 := by
  decide +kernel
/-- Cell 2 at j = 3748: u = 7 + 3748*8 = 29991, B = 17274898, arrivals 67/86. -/
theorem cell2_arrivals :
    iter 67 17274898 = 1 ∧ iter 86 155474081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17274898 ↔ P 155474081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17274898 ≠ iter k 155474081 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3748: u = 11 + 3748*16 = 59979, B = 34547986, arrivals 179/133. -/
theorem cell3_arrivals :
    iter 179 34547986 = 1 ∧ iter 133 310931873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34547986 ↔ P 310931873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 34547986 = iter 178 310931873 := by
  decide +kernel
/-- Cell 4 at j = 3748: u = 19 + 3748*32 = 119955, B = 69094162, arrivals 180/180. -/
theorem cell4_arrivals :
    iter 180 69094162 = 1 ∧ iter 180 621847457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69094162 ↔ P 621847457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 3890936. -/
theorem cell4_meet : iter 20 69094162 = iter 20 621847457 := by
  decide +kernel
/-- Cell 5 at j = 3748: u = 3 + 3748*64 = 239875, B = 138168082, arrivals 154/143. -/
theorem cell5_arrivals :
    iter 154 138168082 = 1 ∧ iter 143 1243512737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138168082 ↔ P 1243512737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138168082 ≠ iter k 1243512737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3748: u = 99 + 3748*128 = 479843, B = 276389650, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 276389650 = 1 ∧ iter 182 2487506849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276389650 ↔ P 2487506849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 623987. -/
theorem cell6_meet : iter 50 276389650 = iter 50 2487506849 := by
  decide +kernel
/-- Cell 7 at j = 3748: u = 35 + 3748*256 = 959523, B = 552685330, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 552685330 = 1 ∧ iter 145 4974167969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552685330 ↔ P 4974167969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55330940. -/
theorem cell7_meet : iter 16 552685330 = iter 16 4974167969 := by
  decide +kernel
/-- Cell 8 at j = 3748: u = 419 + 3748*512 = 1919395, B = 1105571602, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1105571602 = 1 ∧ iter 165 9950144417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105571602 ↔ P 9950144417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 6257. -/
theorem cell8_meet : iter 84 1105571602 = iter 84 9950144417 := by
  decide +kernel
/-- Cell 9 at j = 3748: u = 675 + 3748*1024 = 3838627, B = 2211049234, arrivals 158/166. -/
theorem cell9_arrivals :
    iter 158 2211049234 = 1 ∧ iter 166 19899443105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2211049234 ↔ P 19899443105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2211049234 = iter 165 19899443105 := by
  decide +kernel
/-- Cell 10 at j = 3748: u = 163 + 3748*2048 = 7676067, B = 4421414674, arrivals 148/205. -/
theorem cell10_arrivals :
    iter 148 4421414674 = 1 ∧ iter 205 39792732065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4421414674 ↔ P 39792732065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4421414674 ≠ iter k 39792732065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3748: u = 1187 + 3748*4096 = 15352995, B = 8843325202, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8843325202 = 1 ∧ iter 149 79589926817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8843325202 ↔ P 79589926817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 140062142. -/
theorem cell11_meet : iter 25 8843325202 = iter 25 79589926817 := by
  decide +kernel
/-- Cell 12 at j = 3748: u = 7331 + 3748*8192 = 30710947, B = 17689505554, arrivals 142/188. -/
theorem cell12_arrivals :
    iter 142 17689505554 = 1 ∧ iter 188 159205549985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17689505554 ↔ P 159205549985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17689505554 = iter 187 159205549985 := by
  decide +kernel
/-- Cell 13 at j = 3748: u = 3235 + 3748*16384 = 61410467, B = 35372429074, arrivals 132/151. -/
theorem cell13_arrivals :
    iter 132 35372429074 = 1 ∧ iter 151 318351861665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35372429074 ↔ P 318351861665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35372429074 ≠ iter k 318351861665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3748: u = 11427 + 3748*32768 = 122825891, B = 70747713298, arrivals 163/152. -/
theorem cell14_arrivals :
    iter 163 70747713298 = 1 ∧ iter 152 636729419681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70747713298 ↔ P 636729419681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70747713298 ≠ iter k 636729419681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3748: u = 27811 + 3748*131072 = 491285667, B = 282980544274, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 282980544274 = 1 ∧ iter 192 2546824898465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282980544274 ↔ P 2546824898465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 2998064. -/
theorem cell16_meet : iter 72 282980544274 = iter 72 2546824898465 := by
  decide +kernel
/-- Cell 17 at j = 3748: u = 224419 + 3748*262144 = 982740131, B = 566058315538, arrivals 220/258. -/
theorem cell17_arrivals :
    iter 220 566058315538 = 1 ∧ iter 258 5094524839841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566058315538 ↔ P 5094524839841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 566058315538 = iter 257 5094524839841 := by
  decide +kernel
/-- Cell 18 at j = 3748: u = 93347 + 3748*524288 = 1965124771, B = 1131911868178, arrivals 213/194. -/
theorem cell18_arrivals :
    iter 213 1131911868178 = 1 ∧ iter 194 10187206813601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131911868178 ↔ P 10187206813601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1131911868178 ≠ iter k 10187206813601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3748: u = 409824419 + 3748*452984832 = 1698196974755, B = 978161457458962, arrivals 310/264. -/
theorem cell28_arrivals :
    iter 310 978161457458962 = 1 ∧ iter 264 8803453117130657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978161457458962 ↔ P 8803453117130657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 978161457458962 = iter 309 8803453117130657 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3748: [2, 5, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17274898 ≠ iter k 155474081 ∧
    iter k 138168082 ≠ iter k 1243512737 ∧
    iter k 4421414674 ≠ iter k 39792732065 ∧
    iter k 35372429074 ≠ iter k 318351861665 ∧
    iter k 70747713298 ≠ iter k 636729419681 ∧
    iter k 1131911868178 ≠ iter k 10187206813601 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3748
