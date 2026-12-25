set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1170.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1170, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1170 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1170.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1170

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










/-- Cell 0 at j = 1170: u = 0 + 1170*2 = 2340, B = 1347922, arrivals 60/60. -/
theorem cell0_arrivals :
    iter 60 1347922 = 1 ∧ iter 60 12131297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1347922 ↔ P 12131297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 341579. -/
theorem cell0_meet : iter 21 1347922 = iter 21 12131297 := by
  decide +kernel
/-- Cell 1 at j = 1170: u = 1 + 1170*4 = 4681, B = 2696338, arrivals 61/150. -/
theorem cell1_arrivals :
    iter 61 2696338 = 1 ∧ iter 150 24267041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2696338 ↔ P 24267041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2696338 ≠ iter k 24267041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1170: u = 7 + 1170*8 = 9367, B = 5395474, arrivals 132/78. -/
theorem cell2_arrivals :
    iter 132 5395474 = 1 ∧ iter 78 48559265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5395474 ↔ P 48559265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5395474 = iter 131 48559265 := by
  decide +kernel
/-- Cell 3 at j = 1170: u = 11 + 1170*16 = 18731, B = 10789138, arrivals 147/106. -/
theorem cell3_arrivals :
    iter 147 10789138 = 1 ∧ iter 106 97102241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10789138 ↔ P 97102241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10789138 ≠ iter k 97102241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1170: u = 19 + 1170*32 = 37459, B = 21576466, arrivals 64/172. -/
theorem cell4_arrivals :
    iter 64 21576466 = 1 ∧ iter 172 194188193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21576466 ↔ P 194188193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 21576466 = iter 171 194188193 := by
  decide +kernel
/-- Cell 5 at j = 1170: u = 3 + 1170*64 = 74883, B = 43132690, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 43132690 = 1 ∧ iter 100 388194209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43132690 ↔ P 388194209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 92. -/
theorem cell5_meet : iter 87 43132690 = iter 87 388194209 := by
  decide +kernel
/-- Cell 6 at j = 1170: u = 99 + 1170*128 = 149859, B = 86318866, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 86318866 = 1 ∧ iter 109 776869793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86318866 ↔ P 776869793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 13007. -/
theorem cell6_meet : iter 65 86318866 = iter 65 776869793 := by
  decide +kernel
/-- Cell 7 at j = 1170: u = 35 + 1170*256 = 299555, B = 172543762, arrivals 91/194. -/
theorem cell7_arrivals :
    iter 91 172543762 = 1 ∧ iter 194 1552893857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172543762 ↔ P 1552893857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 172543762 ≠ iter k 1552893857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1170: u = 419 + 1170*512 = 599459, B = 345288466, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 345288466 = 1 ∧ iter 176 3107596193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345288466 ↔ P 3107596193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 58333223. -/
theorem cell8_meet : iter 20 345288466 = iter 20 3107596193 := by
  decide +kernel
/-- Cell 9 at j = 1170: u = 675 + 1170*1024 = 1198755, B = 690482962, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 690482962 = 1 ∧ iter 158 6214346657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690482962 ↔ P 6214346657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 21871982. -/
theorem cell9_meet : iter 24 690482962 = iter 24 6214346657 := by
  decide +kernel
/-- Cell 10 at j = 1170: u = 163 + 1170*2048 = 2396323, B = 1380282130, arrivals 86/170. -/
theorem cell10_arrivals :
    iter 86 1380282130 = 1 ∧ iter 170 12422539169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1380282130 ↔ P 12422539169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1380282130 = iter 169 12422539169 := by
  decide +kernel
/-- Cell 11 at j = 1170: u = 1187 + 1170*4096 = 4793507, B = 2761060114, arrivals 103/198. -/
theorem cell11_arrivals :
    iter 103 2761060114 = 1 ∧ iter 198 24849541025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2761060114 ↔ P 24849541025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2761060114 ≠ iter k 24849541025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1170: u = 7331 + 1170*8192 = 9591971, B = 5524975378, arrivals 172/104. -/
theorem cell12_arrivals :
    iter 172 5524975378 = 1 ∧ iter 104 49724778401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5524975378 ↔ P 49724778401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 5524975378 = iter 171 49724778401 := by
  decide +kernel
/-- Cell 13 at j = 1170: u = 3235 + 1170*16384 = 19172515, B = 11043368722, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 11043368722 = 1 ∧ iter 200 99390318497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11043368722 ↔ P 99390318497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 93388970. -/
theorem cell13_meet : iter 37 11043368722 = iter 37 99390318497 := by
  decide +kernel
/-- Cell 14 at j = 1170: u = 11427 + 1170*32768 = 38349987, B = 22089592594, arrivals 201/163. -/
theorem cell14_arrivals :
    iter 201 22089592594 = 1 ∧ iter 163 198806333345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22089592594 ↔ P 198806333345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 22089592594 = iter 200 198806333345 := by
  decide +kernel
/-- Cell 16 at j = 1170: u = 27811 + 1170*131072 = 153382051, B = 88348061458, arrivals 111/203. -/
theorem cell16_arrivals :
    iter 111 88348061458 = 1 ∧ iter 203 795132553121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88348061458 ↔ P 795132553121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 88348061458 = iter 202 795132553121 := by
  decide +kernel
/-- Cell 17 at j = 1170: u = 224419 + 1170*262144 = 306932899, B = 176793349906, arrivals 120/120. -/
theorem cell17_arrivals :
    iter 120 176793349906 = 1 ∧ iter 120 1591140149153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176793349906 ↔ P 1591140149153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 96, value 2198. -/
theorem cell17_meet : iter 96 176793349906 = iter 96 1591140149153 := by
  decide +kernel
/-- Cell 18 at j = 1170: u = 93347 + 1170*524288 = 613510307, B = 353381936914, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 353381936914 = 1 ∧ iter 205 3180437432225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353381936914 ↔ P 3180437432225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 120, value 1253. -/
theorem cell18_meet : iter 120 353381936914 = iter 120 3180437432225 := by
  decide +kernel
/-- Cell 28 at j = 1170: u = 409824419 + 1170*452984832 = 530402077859, B = 305511596846866, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 305511596846866 = 1 ∧ iter 256 2749604371621793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305511596846866 ↔ P 2749604371621793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 47. -/
theorem cell28_meet : iter 190 305511596846866 = iter 190 2749604371621793 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1170: [1, 3, 7, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2696338 ≠ iter k 24267041 ∧
    iter k 10789138 ≠ iter k 97102241 ∧
    iter k 172543762 ≠ iter k 1552893857 ∧
    iter k 2761060114 ≠ iter k 24849541025 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1170
