set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3768.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3768, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3768 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3768.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3768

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










/-- Cell 0 at j = 3768: u = 0 + 3768*2 = 7536, B = 4340818, arrivals 119/138. -/
theorem cell0_arrivals :
    iter 119 4340818 = 1 ∧ iter 138 39067361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4340818 ↔ P 39067361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4340818 ≠ iter k 39067361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3768: u = 1 + 3768*4 = 15073, B = 8682130, arrivals 139/139. -/
theorem cell1_arrivals :
    iter 139 8682130 = 1 ∧ iter 139 78139169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8682130 ↔ P 78139169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 38675. -/
theorem cell1_meet : iter 30 8682130 = iter 30 78139169 := by
  decide +kernel
/-- Cell 2 at j = 3768: u = 7 + 3768*8 = 30151, B = 17367058, arrivals 121/148. -/
theorem cell2_arrivals :
    iter 121 17367058 = 1 ∧ iter 148 156303521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17367058 ↔ P 156303521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17367058 ≠ iter k 156303521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3768: u = 11 + 3768*16 = 60299, B = 34732306, arrivals 122/106. -/
theorem cell3_arrivals :
    iter 122 34732306 = 1 ∧ iter 106 312590753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34732306 ↔ P 312590753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 34732306 = iter 121 312590753 := by
  decide +kernel
/-- Cell 4 at j = 3768: u = 19 + 3768*32 = 120595, B = 69462802, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 69462802 = 1 ∧ iter 85 625165217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69462802 ↔ P 625165217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 4950740. -/
theorem cell4_meet : iter 26 69462802 = iter 26 625165217 := by
  decide +kernel
/-- Cell 5 at j = 3768: u = 3 + 3768*64 = 241155, B = 138905362, arrivals 227/162. -/
theorem cell5_arrivals :
    iter 227 138905362 = 1 ∧ iter 162 1250148257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138905362 ↔ P 1250148257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138905362 ≠ iter k 1250148257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3768: u = 99 + 3768*128 = 482403, B = 277864210, arrivals 152/109. -/
theorem cell6_arrivals :
    iter 152 277864210 = 1 ∧ iter 109 2500777889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277864210 ↔ P 2500777889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 277864210 ≠ iter k 2500777889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3768: u = 35 + 3768*256 = 964643, B = 555634450, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 555634450 = 1 ∧ iter 118 5000710049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555634450 ↔ P 5000710049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55626185. -/
theorem cell7_meet : iter 16 555634450 = iter 16 5000710049 := by
  decide +kernel
/-- Cell 8 at j = 3768: u = 419 + 3768*512 = 1929635, B = 1111469842, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1111469842 = 1 ∧ iter 146 10003228577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111469842 ↔ P 10003228577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 83454365. -/
theorem cell8_meet : iter 18 1111469842 = iter 18 10003228577 := by
  decide +kernel
/-- Cell 9 at j = 3768: u = 675 + 3768*1024 = 3859107, B = 2222845714, arrivals 128/231. -/
theorem cell9_arrivals :
    iter 128 2222845714 = 1 ∧ iter 231 20005611425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2222845714 ↔ P 20005611425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2222845714 ≠ iter k 20005611425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3768: u = 163 + 3768*2048 = 7717027, B = 4445007634, arrivals 232/205. -/
theorem cell10_arrivals :
    iter 232 4445007634 = 1 ∧ iter 205 40005068705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4445007634 ↔ P 40005068705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4445007634 ≠ iter k 40005068705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3768: u = 1187 + 3768*4096 = 15434915, B = 8890511122, arrivals 217/160. -/
theorem cell11_arrivals :
    iter 217 8890511122 = 1 ∧ iter 160 80014600097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8890511122 ↔ P 80014600097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8890511122 ≠ iter k 80014600097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3768: u = 7331 + 3768*8192 = 30874787, B = 17783877394, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 17783877394 = 1 ∧ iter 158 160054896545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17783877394 ↔ P 160054896545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 35810. -/
theorem cell12_meet : iter 95 17783877394 = iter 95 160054896545 := by
  decide +kernel
/-- Cell 13 at j = 3768: u = 3235 + 3768*16384 = 61738147, B = 35561172754, arrivals 170/376. -/
theorem cell13_arrivals :
    iter 170 35561172754 = 1 ∧ iter 376 320050554785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35561172754 ↔ P 320050554785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 375, value 2. -/
theorem cell13_meet : iter 375 35561172754 = iter 375 320050554785 := by
  decide +kernel
/-- Cell 14 at j = 3768: u = 11427 + 3768*32768 = 123481251, B = 71125200658, arrivals 160/163. -/
theorem cell14_arrivals :
    iter 160 71125200658 = 1 ∧ iter 163 640126805921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71125200658 ↔ P 640126805921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71125200658 ≠ iter k 640126805921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3768: u = 27811 + 3768*131072 = 493907107, B = 284490493714, arrivals 192/165. -/
theorem cell16_arrivals :
    iter 192 284490493714 = 1 ∧ iter 165 2560414443425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284490493714 ↔ P 2560414443425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 284490493714 ≠ iter k 2560414443425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3768: u = 224419 + 3768*262144 = 987983011, B = 569078214418, arrivals 239/166. -/
theorem cell17_arrivals :
    iter 239 569078214418 = 1 ∧ iter 166 5121703929761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569078214418 ↔ P 5121703929761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 569078214418 ≠ iter k 5121703929761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3768: u = 93347 + 3768*524288 = 1975610531, B = 1137951665938, arrivals 99/167. -/
theorem cell18_arrivals :
    iter 99 1137951665938 = 1 ∧ iter 167 10241564993441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137951665938 ↔ P 10241564993441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1137951665938 = iter 166 10241564993441 := by
  decide +kernel
/-- Cell 28 at j = 3768: u = 409824419 + 3768*452984832 = 1707256671395, B = 983379842723602, arrivals 237/367. -/
theorem cell28_arrivals :
    iter 237 983379842723602 = 1 ∧ iter 367 8850418584512417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983379842723602 ↔ P 8850418584512417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 366, value 2. -/
theorem cell28_meet : iter 366 983379842723602 = iter 366 8850418584512417 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3768: [0, 2, 5, 6, 9, 10, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4340818 ≠ iter k 39067361 ∧
    iter k 17367058 ≠ iter k 156303521 ∧
    iter k 138905362 ≠ iter k 1250148257 ∧
    iter k 277864210 ≠ iter k 2500777889 ∧
    iter k 2222845714 ≠ iter k 20005611425 ∧
    iter k 4445007634 ≠ iter k 40005068705 ∧
    iter k 8890511122 ≠ iter k 80014600097 ∧
    iter k 71125200658 ≠ iter k 640126805921 ∧
    iter k 284490493714 ≠ iter k 2560414443425 ∧
    iter k 569078214418 ≠ iter k 5121703929761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3768
