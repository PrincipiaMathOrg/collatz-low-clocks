set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1438.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1438, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1438 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1438.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1438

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










/-- Cell 0 at j = 1438: u = 0 + 1438*2 = 2876, B = 1656658, arrivals 124/124. -/
theorem cell0_arrivals :
    iter 124 1656658 = 1 ∧ iter 124 14909921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1656658 ↔ P 14909921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 43193. -/
theorem cell0_meet : iter 75 1656658 = iter 75 14909921 := by
  decide +kernel
/-- Cell 1 at j = 1438: u = 1 + 1438*4 = 5753, B = 3313810, arrivals 98/117. -/
theorem cell1_arrivals :
    iter 98 3313810 = 1 ∧ iter 117 29824289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3313810 ↔ P 29824289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3313810 ≠ iter k 29824289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1438: u = 7 + 1438*8 = 11511, B = 6630418, arrivals 202/118. -/
theorem cell2_arrivals :
    iter 202 6630418 = 1 ∧ iter 118 59673761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6630418 ↔ P 59673761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 201, value 2. -/
theorem cell2_meet : iter 201 6630418 = iter 201 59673761 := by
  decide +kernel
/-- Cell 3 at j = 1438: u = 11 + 1438*16 = 23019, B = 13259026, arrivals 119/119. -/
theorem cell3_arrivals :
    iter 119 13259026 = 1 ∧ iter 119 119331233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13259026 ↔ P 119331233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 99668. -/
theorem cell3_meet : iter 34 13259026 = iter 34 119331233 := by
  decide +kernel
/-- Cell 4 at j = 1438: u = 19 + 1438*32 = 46035, B = 26516242, arrivals 120/82. -/
theorem cell4_arrivals :
    iter 120 26516242 = 1 ∧ iter 82 238646177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26516242 ↔ P 238646177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 26516242 = iter 119 238646177 := by
  decide +kernel
/-- Cell 5 at j = 1438: u = 3 + 1438*64 = 92035, B = 53012242, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 53012242 = 1 ∧ iter 129 477110177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53012242 ↔ P 477110177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 43193. -/
theorem cell5_meet : iter 80 53012242 = iter 80 477110177 := by
  decide +kernel
/-- Cell 6 at j = 1438: u = 99 + 1438*128 = 184163, B = 106077970, arrivals 252/187. -/
theorem cell6_arrivals :
    iter 252 106077970 = 1 ∧ iter 187 954701729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106077970 ↔ P 954701729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 106077970 ≠ iter k 954701729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1438: u = 35 + 1438*256 = 368163, B = 212061970, arrivals 115/142. -/
theorem cell7_arrivals :
    iter 115 212061970 = 1 ∧ iter 142 1908557729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212061970 ↔ P 1908557729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 212061970 ≠ iter k 1908557729 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1438: u = 419 + 1438*512 = 736675, B = 424324882, arrivals 70/70. -/
theorem cell8_arrivals :
    iter 70 424324882 = 1 ∧ iter 70 3818923937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424324882 ↔ P 3818923937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 47790452. -/
theorem cell8_meet : iter 19 424324882 = iter 19 3818923937 := by
  decide +kernel
/-- Cell 9 at j = 1438: u = 675 + 1438*1024 = 1473187, B = 848555794, arrivals 87/171. -/
theorem cell9_arrivals :
    iter 87 848555794 = 1 ∧ iter 171 7637002145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848555794 ↔ P 7637002145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 848555794 = iter 170 7637002145 := by
  decide +kernel
/-- Cell 10 at j = 1438: u = 163 + 1438*2048 = 2945187, B = 1696427794, arrivals 137/186. -/
theorem cell10_arrivals :
    iter 137 1696427794 = 1 ∧ iter 186 15267850145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1696427794 ↔ P 15267850145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1696427794 ≠ iter k 15267850145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1438: u = 1187 + 1438*4096 = 5891235, B = 3393351442, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 3393351442 = 1 ∧ iter 108 30540162977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3393351442 ↔ P 30540162977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 40308374. -/
theorem cell11_meet : iter 27 3393351442 = iter 27 30540162977 := by
  decide +kernel
/-- Cell 12 at j = 1438: u = 7331 + 1438*8192 = 11787427, B = 6789558034, arrivals 74/174. -/
theorem cell12_arrivals :
    iter 74 6789558034 = 1 ∧ iter 174 61106022305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6789558034 ↔ P 61106022305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 6789558034 = iter 173 61106022305 := by
  decide +kernel
/-- Cell 13 at j = 1438: u = 3235 + 1438*16384 = 23563427, B = 13572534034, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 13572534034 = 1 ∧ iter 137 122152806305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13572534034 ↔ P 122152806305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 100, value 7688. -/
theorem cell13_meet : iter 100 13572534034 = iter 100 122152806305 := by
  decide +kernel
/-- Cell 14 at j = 1438: u = 11427 + 1438*32768 = 47131811, B = 27147923218, arrivals 111/195. -/
theorem cell14_arrivals :
    iter 111 27147923218 = 1 ∧ iter 195 244331308961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27147923218 ↔ P 244331308961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 27147923218 = iter 194 244331308961 := by
  decide +kernel
/-- Cell 16 at j = 1438: u = 27811 + 1438*131072 = 188509347, B = 108581383954, arrivals 208/300. -/
theorem cell16_arrivals :
    iter 208 108581383954 = 1 ∧ iter 300 977232455585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108581383954 ↔ P 977232455585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 299, value 2. -/
theorem cell16_meet : iter 299 108581383954 = iter 299 977232455585 := by
  decide +kernel
/-- Cell 17 at j = 1438: u = 224419 + 1438*262144 = 377187491, B = 217259994898, arrivals 114/193. -/
theorem cell17_arrivals :
    iter 114 217259994898 = 1 ∧ iter 193 1955339954081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217259994898 ↔ P 1955339954081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 217259994898 ≠ iter k 1955339954081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1438: u = 93347 + 1438*524288 = 754019491, B = 434315226898, arrivals 142/172. -/
theorem cell18_arrivals :
    iter 142 434315226898 = 1 ∧ iter 172 3908837042081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434315226898 ↔ P 3908837042081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 434315226898 = iter 171 3908837042081 := by
  decide +kernel
/-- Cell 28 at j = 1438: u = 409824419 + 1438*452984832 = 651802012835, B = 375437959393042, arrivals 231/261. -/
theorem cell28_arrivals :
    iter 231 375437959393042 = 1 ∧ iter 261 3378941634537377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375437959393042 ↔ P 3378941634537377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 375437959393042 = iter 260 3378941634537377 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1438: [1, 6, 7, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3313810 ≠ iter k 29824289 ∧
    iter k 106077970 ≠ iter k 954701729 ∧
    iter k 212061970 ≠ iter k 1908557729 ∧
    iter k 1696427794 ≠ iter k 15267850145 ∧
    iter k 217259994898 ≠ iter k 1955339954081 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1438
