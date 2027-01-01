set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2525.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2525, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2525 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2525.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2525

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










/-- Cell 0 at j = 2525: u = 0 + 2525*2 = 5050, B = 2908882, arrivals 101/66. -/
theorem cell0_arrivals :
    iter 101 2908882 = 1 ∧ iter 66 26179937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2908882 ↔ P 26179937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2908882 ≠ iter k 26179937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2525: u = 1 + 2525*4 = 10101, B = 5818258, arrivals 40/186. -/
theorem cell1_arrivals :
    iter 40 5818258 = 1 ∧ iter 186 52364321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5818258 ↔ P 52364321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 5818258 = iter 185 52364321 := by
  decide +kernel
/-- Cell 2 at j = 2525: u = 7 + 2525*8 = 20207, B = 11639314, arrivals 68/187. -/
theorem cell2_arrivals :
    iter 68 11639314 = 1 ∧ iter 187 104753825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11639314 ↔ P 104753825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11639314 ≠ iter k 104753825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2525: u = 11 + 2525*16 = 40411, B = 23276818, arrivals 142/226. -/
theorem cell3_arrivals :
    iter 142 23276818 = 1 ∧ iter 226 209491361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23276818 ↔ P 209491361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 225, value 2. -/
theorem cell3_meet : iter 225 23276818 = iter 225 209491361 := by
  decide +kernel
/-- Cell 4 at j = 2525: u = 19 + 2525*32 = 80819, B = 46551826, arrivals 105/181. -/
theorem cell4_arrivals :
    iter 105 46551826 = 1 ∧ iter 181 418966433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46551826 ↔ P 418966433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 46551826 = iter 180 418966433 := by
  decide +kernel
/-- Cell 5 at j = 2525: u = 3 + 2525*64 = 161603, B = 93083410, arrivals 209/209. -/
theorem cell5_arrivals :
    iter 209 93083410 = 1 ∧ iter 209 837750689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93083410 ↔ P 837750689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 12594656. -/
theorem cell5_meet : iter 33 93083410 = iter 33 837750689 := by
  decide +kernel
/-- Cell 6 at j = 2525: u = 99 + 2525*128 = 323299, B = 186220306, arrivals 183/153. -/
theorem cell6_arrivals :
    iter 183 186220306 = 1 ∧ iter 153 1675982753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186220306 ↔ P 1675982753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 182, value 2. -/
theorem cell6_meet : iter 182 186220306 = iter 182 1675982753 := by
  decide +kernel
/-- Cell 7 at j = 2525: u = 35 + 2525*256 = 646435, B = 372346642, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 372346642 = 1 ∧ iter 165 3351119777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372346642 ↔ P 3351119777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 354638. -/
theorem cell7_meet : iter 56 372346642 = iter 56 3351119777 := by
  decide +kernel
/-- Cell 8 at j = 2525: u = 419 + 2525*512 = 1293219, B = 744894226, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 744894226 = 1 ∧ iter 185 6704048033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744894226 ↔ P 6704048033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 8848325. -/
theorem cell8_meet : iter 27 744894226 = iter 27 6704048033 := by
  decide +kernel
/-- Cell 9 at j = 2525: u = 675 + 2525*1024 = 2586275, B = 1489694482, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1489694482 = 1 ∧ iter 194 13407250337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1489694482 ↔ P 13407250337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 14033. -/
theorem cell9_meet : iter 69 1489694482 = iter 69 13407250337 := by
  decide +kernel
/-- Cell 10 at j = 2525: u = 163 + 2525*2048 = 5171363, B = 2978705170, arrivals 233/214. -/
theorem cell10_arrivals :
    iter 233 2978705170 = 1 ∧ iter 214 26808346529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2978705170 ↔ P 26808346529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2978705170 ≠ iter k 26808346529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2525: u = 1187 + 2525*4096 = 10343587, B = 5957906194, arrivals 188/158. -/
theorem cell11_arrivals :
    iter 188 5957906194 = 1 ∧ iter 158 53621155745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5957906194 ↔ P 53621155745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5957906194 = iter 187 53621155745 := by
  decide +kernel
/-- Cell 12 at j = 2525: u = 7331 + 2525*8192 = 20692131, B = 11918667538, arrivals 197/143. -/
theorem cell12_arrivals :
    iter 197 11918667538 = 1 ∧ iter 143 107268007841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11918667538 ↔ P 107268007841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 11918667538 = iter 196 107268007841 := by
  decide +kernel
/-- Cell 13 at j = 2525: u = 3235 + 2525*16384 = 41372835, B = 23830753042, arrivals 171/114. -/
theorem cell13_arrivals :
    iter 171 23830753042 = 1 ∧ iter 114 214476777377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23830753042 ↔ P 214476777377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23830753042 ≠ iter k 214476777377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2525: u = 11427 + 2525*32768 = 82750627, B = 47664361234, arrivals 313/134. -/
theorem cell14_arrivals :
    iter 313 47664361234 = 1 ∧ iter 134 428979251105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47664361234 ↔ P 428979251105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47664361234 ≠ iter k 428979251105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2525: u = 27811 + 2525*131072 = 330984611, B = 190647136018, arrivals 147/136. -/
theorem cell16_arrivals :
    iter 147 190647136018 = 1 ∧ iter 136 1715824224161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190647136018 ↔ P 1715824224161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 190647136018 ≠ iter k 1715824224161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2525: u = 224419 + 2525*262144 = 662138019, B = 381391499026, arrivals 259/259. -/
theorem cell17_arrivals :
    iter 259 381391499026 = 1 ∧ iter 259 3432523491233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381391499026 ↔ P 3432523491233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 77933. -/
theorem cell17_meet : iter 130 381391499026 = iter 130 3432523491233 := by
  decide +kernel
/-- Cell 18 at j = 2525: u = 93347 + 2525*524288 = 1323920547, B = 762578235154, arrivals 168/233. -/
theorem cell18_arrivals :
    iter 168 762578235154 = 1 ∧ iter 233 6863204116385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762578235154 ↔ P 6863204116385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 762578235154 ≠ iter k 6863204116385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2525: u = 409824419 + 2525*452984832 = 1144196525219, B = 659057198526226, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 659057198526226 = 1 ∧ iter 227 5931514786736033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659057198526226 ↔ P 5931514786736033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 29027917451. -/
theorem cell28_meet : iter 43 659057198526226 = iter 43 5931514786736033 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2525: [0, 2, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2908882 ≠ iter k 26179937 ∧
    iter k 11639314 ≠ iter k 104753825 ∧
    iter k 2978705170 ≠ iter k 26808346529 ∧
    iter k 23830753042 ≠ iter k 214476777377 ∧
    iter k 47664361234 ≠ iter k 428979251105 ∧
    iter k 190647136018 ≠ iter k 1715824224161 ∧
    iter k 762578235154 ≠ iter k 6863204116385 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2525
