set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2522.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2522, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2522 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2522.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2522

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










/-- Cell 0 at j = 2522: u = 0 + 2522*2 = 5044, B = 2905426, arrivals 177/147. -/
theorem cell0_arrivals :
    iter 177 2905426 = 1 ∧ iter 147 26148833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2905426 ↔ P 26148833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2905426 = iter 176 26148833 := by
  decide +kernel
/-- Cell 1 at j = 2522: u = 1 + 2522*4 = 10089, B = 5811346, arrivals 159/140. -/
theorem cell1_arrivals :
    iter 159 5811346 = 1 ∧ iter 140 52302113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5811346 ↔ P 52302113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5811346 ≠ iter k 52302113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2522: u = 7 + 2522*8 = 20183, B = 11625490, arrivals 114/103. -/
theorem cell2_arrivals :
    iter 114 11625490 = 1 ∧ iter 103 104629409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11625490 ↔ P 104629409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11625490 ≠ iter k 104629409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2522: u = 11 + 2522*16 = 40363, B = 23249170, arrivals 85/104. -/
theorem cell3_arrivals :
    iter 85 23249170 = 1 ∧ iter 104 209242529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23249170 ↔ P 209242529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23249170 ≠ iter k 209242529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2522: u = 19 + 2522*32 = 80723, B = 46496530, arrivals 124/124. -/
theorem cell4_arrivals :
    iter 124 46496530 = 1 ∧ iter 124 418468769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46496530 ↔ P 418468769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 38. -/
theorem cell4_meet : iter 109 46496530 = iter 109 418468769 := by
  decide +kernel
/-- Cell 5 at j = 2522: u = 3 + 2522*64 = 161411, B = 92972818, arrivals 144/90. -/
theorem cell5_arrivals :
    iter 144 92972818 = 1 ∧ iter 90 836755361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92972818 ↔ P 836755361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 92972818 = iter 143 836755361 := by
  decide +kernel
/-- Cell 6 at j = 2522: u = 99 + 2522*128 = 322915, B = 185999122, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 185999122 = 1 ∧ iter 107 1673992097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185999122 ↔ P 1673992097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 80, value 209. -/
theorem cell6_meet : iter 80 185999122 = iter 80 1673992097 := by
  decide +kernel
/-- Cell 7 at j = 2522: u = 35 + 2522*256 = 645667, B = 371904274, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 371904274 = 1 ∧ iter 146 3347138465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371904274 ↔ P 3347138465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 5890286. -/
theorem cell7_meet : iter 25 371904274 = iter 25 3347138465 := by
  decide +kernel
/-- Cell 8 at j = 2522: u = 419 + 2522*512 = 1291683, B = 744009490, arrivals 158/185. -/
theorem cell8_arrivals :
    iter 158 744009490 = 1 ∧ iter 185 6696085409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744009490 ↔ P 6696085409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 744009490 ≠ iter k 6696085409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2522: u = 675 + 2522*1024 = 2583203, B = 1487925010, arrivals 129/194. -/
theorem cell9_arrivals :
    iter 129 1487925010 = 1 ∧ iter 194 13391325089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1487925010 ↔ P 13391325089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1487925010 ≠ iter k 13391325089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2522: u = 163 + 2522*2048 = 5165219, B = 2975166226, arrivals 187/157. -/
theorem cell10_arrivals :
    iter 187 2975166226 = 1 ∧ iter 157 26776496033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2975166226 ↔ P 26776496033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2975166226 = iter 186 26776496033 := by
  decide +kernel
/-- Cell 11 at j = 2522: u = 1187 + 2522*4096 = 10331299, B = 5950828306, arrivals 169/158. -/
theorem cell11_arrivals :
    iter 169 5950828306 = 1 ∧ iter 158 53557454753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5950828306 ↔ P 53557454753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5950828306 ≠ iter k 53557454753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2522: u = 7331 + 2522*8192 = 20667555, B = 11904511762, arrivals 151/208. -/
theorem cell12_arrivals :
    iter 151 11904511762 = 1 ∧ iter 208 107140605857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11904511762 ↔ P 107140605857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11904511762 ≠ iter k 107140605857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2522: u = 3235 + 2522*16384 = 41323683, B = 23802441490, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 23802441490 = 1 ∧ iter 160 214221973409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23802441490 ↔ P 214221973409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 344. -/
theorem cell13_meet : iter 137 23802441490 = iter 137 214221973409 := by
  decide +kernel
/-- Cell 14 at j = 2522: u = 11427 + 2522*32768 = 82652323, B = 47607738130, arrivals 153/218. -/
theorem cell14_arrivals :
    iter 153 47607738130 = 1 ∧ iter 218 428469643169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47607738130 ↔ P 428469643169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47607738130 ≠ iter k 428469643169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2522: u = 27811 + 2522*131072 = 330591395, B = 190420643602, arrivals 155/163. -/
theorem cell16_arrivals :
    iter 155 190420643602 = 1 ∧ iter 163 1713785792417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190420643602 ↔ P 1713785792417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 190420643602 = iter 162 1713785792417 := by
  decide +kernel
/-- Cell 17 at j = 2522: u = 224419 + 2522*262144 = 661351587, B = 380938514194, arrivals 118/156. -/
theorem cell17_arrivals :
    iter 118 380938514194 = 1 ∧ iter 156 3428446627745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380938514194 ↔ P 3428446627745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 380938514194 = iter 155 3428446627745 := by
  decide +kernel
/-- Cell 18 at j = 2522: u = 93347 + 2522*524288 = 1322347683, B = 761672265490, arrivals 165/195. -/
theorem cell18_arrivals :
    iter 165 761672265490 = 1 ∧ iter 195 6855050389409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761672265490 ↔ P 6855050389409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 761672265490 = iter 194 6855050389409 := by
  decide +kernel
/-- Cell 28 at j = 2522: u = 409824419 + 2522*452984832 = 1142837570723, B = 658274440736530, arrivals 208/246. -/
theorem cell28_arrivals :
    iter 208 658274440736530 = 1 ∧ iter 246 5924469966628769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658274440736530 ↔ P 5924469966628769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 658274440736530 = iter 245 5924469966628769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2522: [1, 2, 3, 8, 9, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5811346 ≠ iter k 52302113 ∧
    iter k 11625490 ≠ iter k 104629409 ∧
    iter k 23249170 ≠ iter k 209242529 ∧
    iter k 744009490 ≠ iter k 6696085409 ∧
    iter k 1487925010 ≠ iter k 13391325089 ∧
    iter k 5950828306 ≠ iter k 53557454753 ∧
    iter k 11904511762 ≠ iter k 107140605857 ∧
    iter k 47607738130 ≠ iter k 428469643169 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2522
