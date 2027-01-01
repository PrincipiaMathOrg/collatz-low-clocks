set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2648.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2648, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2648 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2648.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2648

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










/-- Cell 0 at j = 2648: u = 0 + 2648*2 = 5296, B = 3050578, arrivals 90/158. -/
theorem cell0_arrivals :
    iter 90 3050578 = 1 ∧ iter 158 27455201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3050578 ↔ P 27455201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 3050578 = iter 157 27455201 := by
  decide +kernel
/-- Cell 1 at j = 2648: u = 1 + 2648*4 = 10593, B = 6101650, arrivals 186/75. -/
theorem cell1_arrivals :
    iter 186 6101650 = 1 ∧ iter 75 54914849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6101650 ↔ P 54914849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6101650 ≠ iter k 54914849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2648: u = 7 + 2648*8 = 21191, B = 12206098, arrivals 76/130. -/
theorem cell2_arrivals :
    iter 76 12206098 = 1 ∧ iter 130 109854881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12206098 ↔ P 109854881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 12206098 = iter 129 109854881 := by
  decide +kernel
/-- Cell 3 at j = 2648: u = 11 + 2648*16 = 42379, B = 24410386, arrivals 169/131. -/
theorem cell3_arrivals :
    iter 169 24410386 = 1 ∧ iter 131 219693473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24410386 ↔ P 219693473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24410386 = iter 168 219693473 := by
  decide +kernel
/-- Cell 4 at j = 2648: u = 19 + 2648*32 = 84755, B = 48818962, arrivals 62/254. -/
theorem cell4_arrivals :
    iter 62 48818962 = 1 ∧ iter 254 439370657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48818962 ↔ P 439370657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 253, value 2. -/
theorem cell4_meet : iter 253 48818962 = iter 253 439370657 := by
  decide +kernel
/-- Cell 5 at j = 2648: u = 3 + 2648*64 = 169475, B = 97617682, arrivals 190/190. -/
theorem cell5_arrivals :
    iter 190 97617682 = 1 ∧ iter 190 878559137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97617682 ↔ P 878559137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 1238267. -/
theorem cell5_meet : iter 38 97617682 = iter 38 878559137 := by
  decide +kernel
/-- Cell 6 at j = 2648: u = 99 + 2648*128 = 339043, B = 195288850, arrivals 96/172. -/
theorem cell6_arrivals :
    iter 96 195288850 = 1 ∧ iter 172 1757599649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195288850 ↔ P 1757599649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 195288850 = iter 171 1757599649 := by
  decide +kernel
/-- Cell 7 at j = 2648: u = 35 + 2648*256 = 677923, B = 390483730, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 390483730 = 1 ∧ iter 135 3514353569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390483730 ↔ P 3514353569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39092465. -/
theorem cell7_meet : iter 16 390483730 = iter 16 3514353569 := by
  decide +kernel
/-- Cell 8 at j = 2648: u = 419 + 2648*512 = 1356195, B = 781168402, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 781168402 = 1 ∧ iter 174 7030515617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781168402 ↔ P 7030515617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 58653785. -/
theorem cell8_meet : iter 18 781168402 = iter 18 7030515617 := by
  decide +kernel
/-- Cell 9 at j = 2648: u = 675 + 2648*1024 = 2712227, B = 1562242834, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 1562242834 = 1 ∧ iter 151 14060185505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1562242834 ↔ P 14060185505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 6958991. -/
theorem cell9_meet : iter 30 1562242834 = iter 30 14060185505 := by
  decide +kernel
/-- Cell 10 at j = 2648: u = 163 + 2648*2048 = 5423267, B = 3123801874, arrivals 138/138. -/
theorem cell10_arrivals :
    iter 138 3123801874 = 1 ∧ iter 138 28114216865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3123801874 ↔ P 28114216865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 38. -/
theorem cell10_meet : iter 123 3123801874 = iter 123 28114216865 := by
  decide +kernel
/-- Cell 11 at j = 2648: u = 1187 + 2648*4096 = 10847395, B = 6248099602, arrivals 226/93. -/
theorem cell11_arrivals :
    iter 226 6248099602 = 1 ∧ iter 93 56232896417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6248099602 ↔ P 56232896417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6248099602 ≠ iter k 56232896417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2648: u = 7331 + 2648*8192 = 21699747, B = 12499054354, arrivals 140/140. -/
theorem cell12_arrivals :
    iter 140 12499054354 = 1 ∧ iter 140 112491489185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12499054354 ↔ P 112491489185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 38. -/
theorem cell12_meet : iter 125 12499054354 = iter 125 112491489185 := by
  decide +kernel
/-- Cell 13 at j = 2648: u = 3235 + 2648*16384 = 43388067, B = 24991526674, arrivals 198/225. -/
theorem cell13_arrivals :
    iter 198 24991526674 = 1 ∧ iter 225 224923740065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24991526674 ↔ P 224923740065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24991526674 ≠ iter k 224923740065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2648: u = 11427 + 2648*32768 = 86781091, B = 49985908498, arrivals 180/153. -/
theorem cell14_arrivals :
    iter 180 49985908498 = 1 ∧ iter 153 449873176481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49985908498 ↔ P 449873176481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49985908498 ≠ iter k 449873176481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2648: u = 27811 + 2648*131072 = 347106467, B = 199933325074, arrivals 228/144. -/
theorem cell16_arrivals :
    iter 228 199933325074 = 1 ∧ iter 144 1799399925665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199933325074 ↔ P 1799399925665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 199933325074 = iter 227 1799399925665 := by
  decide +kernel
/-- Cell 17 at j = 2648: u = 224419 + 2648*262144 = 694381731, B = 399963877138, arrivals 145/145. -/
theorem cell17_arrivals :
    iter 145 399963877138 = 1 ∧ iter 145 3599674894241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399963877138 ↔ P 3599674894241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 38. -/
theorem cell17_meet : iter 130 399963877138 = iter 130 3599674894241 := by
  decide +kernel
/-- Cell 18 at j = 2648: u = 93347 + 2648*524288 = 1388407971, B = 799722991378, arrivals 173/249. -/
theorem cell18_arrivals :
    iter 173 799722991378 = 1 ∧ iter 249 7197506922401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799722991378 ↔ P 7197506922401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 248, value 2. -/
theorem cell18_meet : iter 248 799722991378 = iter 248 7197506922401 := by
  decide +kernel
/-- Cell 28 at j = 2648: u = 409824419 + 2648*452984832 = 1199913659555, B = 691150267903762, arrivals 273/189. -/
theorem cell28_arrivals :
    iter 273 691150267903762 = 1 ∧ iter 189 6220352411133857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691150267903762 ↔ P 6220352411133857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 691150267903762 = iter 272 6220352411133857 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2648: [1, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6101650 ≠ iter k 54914849 ∧
    iter k 6248099602 ≠ iter k 56232896417 ∧
    iter k 24991526674 ≠ iter k 224923740065 ∧
    iter k 49985908498 ≠ iter k 449873176481 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2648
