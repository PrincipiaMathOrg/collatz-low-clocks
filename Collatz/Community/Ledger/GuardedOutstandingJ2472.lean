set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2472.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2472, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2472 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2472.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2472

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










/-- Cell 0 at j = 2472: u = 0 + 2472*2 = 4944, B = 2847826, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 2847826 = 1 ∧ iter 158 25630433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2847826 ↔ P 25630433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 47. -/
theorem cell0_meet : iter 92 2847826 = iter 92 25630433 := by
  decide +kernel
/-- Cell 1 at j = 2472: u = 1 + 2472*4 = 9889, B = 5696146, arrivals 75/140. -/
theorem cell1_arrivals :
    iter 75 5696146 = 1 ∧ iter 140 51265313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5696146 ↔ P 51265313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5696146 ≠ iter k 51265313 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2472: u = 7 + 2472*8 = 19783, B = 11395090, arrivals 198/122. -/
theorem cell2_arrivals :
    iter 198 11395090 = 1 ∧ iter 122 102555809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11395090 ↔ P 102555809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 11395090 = iter 197 102555809 := by
  decide +kernel
/-- Cell 3 at j = 2472: u = 11 + 2472*16 = 39563, B = 22788370, arrivals 172/134. -/
theorem cell3_arrivals :
    iter 172 22788370 = 1 ∧ iter 134 205095329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22788370 ↔ P 205095329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 22788370 = iter 171 205095329 := by
  decide +kernel
/-- Cell 4 at j = 2472: u = 19 + 2472*32 = 79123, B = 45574930, arrivals 246/246. -/
theorem cell4_arrivals :
    iter 246 45574930 = 1 ∧ iter 246 410174369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45574930 ↔ P 410174369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 5203001. -/
theorem cell4_meet : iter 38 45574930 = iter 38 410174369 := by
  decide +kernel
/-- Cell 5 at j = 2472: u = 3 + 2472*64 = 158211, B = 91129618, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 91129618 = 1 ∧ iter 163 820166561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91129618 ↔ P 820166561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 9875378. -/
theorem cell5_meet : iter 46 91129618 = iter 46 820166561 := by
  decide +kernel
/-- Cell 6 at j = 2472: u = 99 + 2472*128 = 316515, B = 182312722, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 182312722 = 1 ∧ iter 137 1640814497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182312722 ↔ P 1640814497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 58, value 130232. -/
theorem cell6_meet : iter 58 182312722 = iter 58 1640814497 := by
  decide +kernel
/-- Cell 7 at j = 2472: u = 35 + 2472*256 = 632867, B = 364531474, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 364531474 = 1 ∧ iter 165 3280783265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364531474 ↔ P 3280783265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36494309. -/
theorem cell7_meet : iter 16 364531474 = iter 16 3280783265 := by
  decide +kernel
/-- Cell 8 at j = 2472: u = 419 + 2472*512 = 1266083, B = 729263890, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 729263890 = 1 ∧ iter 112 6563375009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729263890 ↔ P 6563375009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 54756551. -/
theorem cell8_meet : iter 18 729263890 = iter 18 6563375009 := by
  decide +kernel
/-- Cell 9 at j = 2472: u = 675 + 2472*1024 = 2532003, B = 1458433810, arrivals 162/148. -/
theorem cell9_arrivals :
    iter 162 1458433810 = 1 ∧ iter 148 13125904289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1458433810 ↔ P 13125904289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1458433810 = iter 161 13125904289 := by
  decide +kernel
/-- Cell 10 at j = 2472: u = 163 + 2472*2048 = 5062819, B = 2916183826, arrivals 168/168. -/
theorem cell10_arrivals :
    iter 168 2916183826 = 1 ∧ iter 168 26245654433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2916183826 ↔ P 26245654433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 47. -/
theorem cell10_meet : iter 102 2916183826 = iter 102 26245654433 := by
  decide +kernel
/-- Cell 11 at j = 2472: u = 1187 + 2472*4096 = 10126499, B = 5832863506, arrivals 115/169. -/
theorem cell11_arrivals :
    iter 115 5832863506 = 1 ∧ iter 169 52495771553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5832863506 ↔ P 52495771553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5832863506 = iter 168 52495771553 := by
  decide +kernel
/-- Cell 12 at j = 2472: u = 7331 + 2472*8192 = 20257955, B = 11668582162, arrivals 135/132. -/
theorem cell12_arrivals :
    iter 135 11668582162 = 1 ∧ iter 132 105017239457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11668582162 ↔ P 105017239457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11668582162 ≠ iter k 105017239457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2472: u = 3235 + 2472*16384 = 40504483, B = 23330582290, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 23330582290 = 1 ∧ iter 171 209975240609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23330582290 ↔ P 209975240609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 158015495. -/
theorem cell13_meet : iter 50 23330582290 = iter 50 209975240609 := by
  decide +kernel
/-- Cell 14 at j = 2472: u = 11427 + 2472*32768 = 81013923, B = 46664019730, arrivals 153/199. -/
theorem cell14_arrivals :
    iter 153 46664019730 = 1 ∧ iter 199 419976177569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46664019730 ↔ P 419976177569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 46664019730 = iter 198 419976177569 := by
  decide +kernel
/-- Cell 16 at j = 2472: u = 27811 + 2472*131072 = 324037795, B = 186645770002, arrivals 174/185. -/
theorem cell16_arrivals :
    iter 174 186645770002 = 1 ∧ iter 185 1679811930017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186645770002 ↔ P 1679811930017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 186645770002 ≠ iter k 1679811930017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2472: u = 224419 + 2472*262144 = 648244387, B = 373388766994, arrivals 175/137. -/
theorem cell17_arrivals :
    iter 175 373388766994 = 1 ∧ iter 137 3360498902945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373388766994 ↔ P 3360498902945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 373388766994 = iter 174 3360498902945 := by
  decide +kernel
/-- Cell 18 at j = 2472: u = 93347 + 2472*524288 = 1296133283, B = 746572771090, arrivals 241/176. -/
theorem cell18_arrivals :
    iter 241 746572771090 = 1 ∧ iter 176 6719154939809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746572771090 ↔ P 6719154939809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 746572771090 ≠ iter k 6719154939809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2472: u = 409824419 + 2472*452984832 = 1120188329123, B = 645228477574930, arrivals 406/292. -/
theorem cell28_arrivals :
    iter 406 645228477574930 = 1 ∧ iter 292 5807056298174369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645228477574930 ↔ P 5807056298174369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 405, value 2. -/
theorem cell28_meet : iter 405 645228477574930 = iter 405 5807056298174369 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2472: [1, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5696146 ≠ iter k 51265313 ∧
    iter k 11668582162 ≠ iter k 105017239457 ∧
    iter k 186645770002 ≠ iter k 1679811930017 ∧
    iter k 746572771090 ≠ iter k 6719154939809 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2472
