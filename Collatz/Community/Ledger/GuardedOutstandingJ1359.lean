set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1359.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1359, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1359 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1359.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1359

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










/-- Cell 0 at j = 1359: u = 0 + 1359*2 = 2718, B = 1565650, arrivals 116/116. -/
theorem cell0_arrivals :
    iter 116 1565650 = 1 ∧ iter 116 14090849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1565650 ↔ P 14090849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 223175. -/
theorem cell0_meet : iter 25 1565650 = iter 25 14090849 := by
  decide +kernel
/-- Cell 1 at j = 1359: u = 1 + 1359*4 = 5437, B = 3131794, arrivals 109/193. -/
theorem cell1_arrivals :
    iter 109 3131794 = 1 ∧ iter 193 28186145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3131794 ↔ P 28186145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 3131794 = iter 192 28186145 := by
  decide +kernel
/-- Cell 2 at j = 1359: u = 7 + 1359*8 = 10879, B = 6266386, arrivals 72/148. -/
theorem cell2_arrivals :
    iter 72 6266386 = 1 ∧ iter 148 56397473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6266386 ↔ P 56397473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 6266386 = iter 147 56397473 := by
  decide +kernel
/-- Cell 3 at j = 1359: u = 11 + 1359*16 = 21755, B = 12530962, arrivals 57/122. -/
theorem cell3_arrivals :
    iter 57 12530962 = 1 ∧ iter 122 112778657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12530962 ↔ P 112778657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12530962 ≠ iter k 112778657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1359: u = 19 + 1359*32 = 43507, B = 25060114, arrivals 131/177. -/
theorem cell4_arrivals :
    iter 131 25060114 = 1 ∧ iter 177 225541025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25060114 ↔ P 225541025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 25060114 = iter 176 225541025 := by
  decide +kernel
/-- Cell 5 at j = 1359: u = 3 + 1359*64 = 86979, B = 50099986, arrivals 108/140. -/
theorem cell5_arrivals :
    iter 108 50099986 = 1 ∧ iter 140 450899873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50099986 ↔ P 450899873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 50099986 = iter 139 450899873 := by
  decide +kernel
/-- Cell 6 at j = 1359: u = 99 + 1359*128 = 174051, B = 100253458, arrivals 179/152. -/
theorem cell6_arrivals :
    iter 179 100253458 = 1 ∧ iter 152 902281121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100253458 ↔ P 902281121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 100253458 ≠ iter k 902281121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1359: u = 35 + 1359*256 = 347939, B = 200412946, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 200412946 = 1 ∧ iter 96 1803716513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200412946 ↔ P 1803716513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 45143831. -/
theorem cell7_meet : iter 18 200412946 = iter 18 1803716513 := by
  decide +kernel
/-- Cell 8 at j = 1359: u = 419 + 1359*512 = 696227, B = 401026834, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 401026834 = 1 ∧ iter 200 3609241505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401026834 ↔ P 3609241505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 107, value 3881. -/
theorem cell8_meet : iter 107 401026834 = iter 107 3609241505 := by
  decide +kernel
/-- Cell 9 at j = 1359: u = 675 + 1359*1024 = 1392291, B = 801959698, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 801959698 = 1 ∧ iter 128 7217637281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801959698 ↔ P 7217637281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 21433916. -/
theorem cell9_meet : iter 29 801959698 = iter 29 7217637281 := by
  decide +kernel
/-- Cell 10 at j = 1359: u = 163 + 1359*2048 = 2783395, B = 1603235602, arrivals 145/129. -/
theorem cell10_arrivals :
    iter 145 1603235602 = 1 ∧ iter 129 14429120417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1603235602 ↔ P 14429120417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 1603235602 = iter 144 14429120417 := by
  decide +kernel
/-- Cell 11 at j = 1359: u = 1187 + 1359*4096 = 5567651, B = 3206967058, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 3206967058 = 1 ∧ iter 203 28862703521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3206967058 ↔ P 28862703521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 90605. -/
theorem cell11_meet : iter 69 3206967058 = iter 69 28862703521 := by
  decide +kernel
/-- Cell 12 at j = 1359: u = 7331 + 1359*8192 = 11140259, B = 6416789266, arrivals 158/196. -/
theorem cell12_arrivals :
    iter 158 6416789266 = 1 ∧ iter 196 57751103393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6416789266 ↔ P 57751103393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 6416789266 = iter 195 57751103393 := by
  decide +kernel
/-- Cell 13 at j = 1359: u = 3235 + 1359*16384 = 22269091, B = 12826996498, arrivals 140/148. -/
theorem cell13_arrivals :
    iter 140 12826996498 = 1 ∧ iter 148 115442968481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12826996498 ↔ P 115442968481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 12826996498 = iter 147 115442968481 := by
  decide +kernel
/-- Cell 14 at j = 1359: u = 11427 + 1359*32768 = 44543139, B = 25656848146, arrivals 187/206. -/
theorem cell14_arrivals :
    iter 187 25656848146 = 1 ∧ iter 206 230911633313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25656848146 ↔ P 230911633313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25656848146 ≠ iter k 230911633313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1359: u = 27811 + 1359*131072 = 178154659, B = 102617083666, arrivals 105/105. -/
theorem cell16_arrivals :
    iter 105 102617083666 = 1 ∧ iter 105 923553752993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102617083666 ↔ P 923553752993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 128561195. -/
theorem cell16_meet : iter 35 102617083666 = iter 35 923553752993 := by
  decide +kernel
/-- Cell 17 at j = 1359: u = 224419 + 1359*262144 = 356478115, B = 205331394322, arrivals 133/133. -/
theorem cell17_arrivals :
    iter 133 205331394322 = 1 ∧ iter 133 1847982548897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205331394322 ↔ P 1847982548897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 5722994. -/
theorem cell17_meet : iter 50 205331394322 = iter 50 1847982548897 := by
  decide +kernel
/-- Cell 18 at j = 1359: u = 93347 + 1359*524288 = 712600739, B = 410458025746, arrivals 164/210. -/
theorem cell18_arrivals :
    iter 164 410458025746 = 1 ∧ iter 210 3694122231713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410458025746 ↔ P 3694122231713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 410458025746 = iter 209 3694122231713 := by
  decide +kernel
/-- Cell 28 at j = 1359: u = 409824419 + 1359*452984832 = 616016211107, B = 354825337597714, arrivals 261/272. -/
theorem cell28_arrivals :
    iter 261 354825337597714 = 1 ∧ iter 272 3193428038379425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354825337597714 ↔ P 3193428038379425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 354825337597714 ≠ iter k 3193428038379425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1359: [3, 6, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12530962 ≠ iter k 112778657 ∧
    iter k 100253458 ≠ iter k 902281121 ∧
    iter k 25656848146 ≠ iter k 230911633313 ∧
    iter k 354825337597714 ≠ iter k 3193428038379425 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1359
