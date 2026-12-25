set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2599.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2599, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2599 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2599.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2599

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










/-- Cell 0 at j = 2599: u = 0 + 2599*2 = 5198, B = 2994130, arrivals 101/77. -/
theorem cell0_arrivals :
    iter 101 2994130 = 1 ∧ iter 77 26947169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2994130 ↔ P 26947169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2994130 = iter 100 26947169 := by
  decide +kernel
/-- Cell 1 at j = 2599: u = 1 + 2599*4 = 10397, B = 5988754, arrivals 148/167. -/
theorem cell1_arrivals :
    iter 148 5988754 = 1 ∧ iter 167 53898785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5988754 ↔ P 53898785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5988754 ≠ iter k 53898785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2599: u = 7 + 2599*8 = 20799, B = 11980306, arrivals 79/187. -/
theorem cell2_arrivals :
    iter 79 11980306 = 1 ∧ iter 187 107822753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11980306 ↔ P 107822753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11980306 = iter 186 107822753 := by
  decide +kernel
/-- Cell 3 at j = 2599: u = 11 + 2599*16 = 41595, B = 23958802, arrivals 80/180. -/
theorem cell3_arrivals :
    iter 80 23958802 = 1 ∧ iter 180 215629217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23958802 ↔ P 215629217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 23958802 = iter 179 215629217 := by
  decide +kernel
/-- Cell 4 at j = 2599: u = 19 + 2599*32 = 83187, B = 47915794, arrivals 143/113. -/
theorem cell4_arrivals :
    iter 143 47915794 = 1 ∧ iter 113 431242145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47915794 ↔ P 431242145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 47915794 = iter 142 431242145 := by
  decide +kernel
/-- Cell 5 at j = 2599: u = 3 + 2599*64 = 166339, B = 95811346, arrivals 98/182. -/
theorem cell5_arrivals :
    iter 98 95811346 = 1 ∧ iter 182 862302113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95811346 ↔ P 862302113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 95811346 = iter 181 862302113 := by
  decide +kernel
/-- Cell 6 at j = 2599: u = 99 + 2599*128 = 332771, B = 191676178, arrivals 115/164. -/
theorem cell6_arrivals :
    iter 115 191676178 = 1 ∧ iter 164 1725085601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191676178 ↔ P 1725085601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 191676178 ≠ iter k 1725085601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2599: u = 35 + 2599*256 = 665379, B = 383258386, arrivals 89/84. -/
theorem cell7_arrivals :
    iter 89 383258386 = 1 ∧ iter 84 3449325473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383258386 ↔ P 3449325473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 383258386 ≠ iter k 3449325473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2599: u = 419 + 2599*512 = 1331107, B = 766717714, arrivals 174/101. -/
theorem cell8_arrivals :
    iter 174 766717714 = 1 ∧ iter 101 6900459425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766717714 ↔ P 6900459425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 766717714 ≠ iter k 6900459425 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2599: u = 675 + 2599*1024 = 2662051, B = 1533341458, arrivals 64/186. -/
theorem cell9_arrivals :
    iter 64 1533341458 = 1 ∧ iter 186 13800073121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1533341458 ↔ P 13800073121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1533341458 = iter 185 13800073121 := by
  decide +kernel
/-- Cell 10 at j = 2599: u = 163 + 2599*2048 = 5322915, B = 3065999122, arrivals 103/241. -/
theorem cell10_arrivals :
    iter 103 3065999122 = 1 ∧ iter 241 27593992097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3065999122 ↔ P 27593992097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 3065999122 = iter 240 27593992097 := by
  decide +kernel
/-- Cell 11 at j = 2599: u = 1187 + 2599*4096 = 10646691, B = 6132494098, arrivals 177/88. -/
theorem cell11_arrivals :
    iter 177 6132494098 = 1 ∧ iter 88 55192446881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6132494098 ↔ P 55192446881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6132494098 ≠ iter k 55192446881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2599: u = 7331 + 2599*8192 = 21298339, B = 12267843346, arrivals 121/189. -/
theorem cell12_arrivals :
    iter 121 12267843346 = 1 ∧ iter 189 110410590113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12267843346 ↔ P 110410590113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 12267843346 = iter 188 110410590113 := by
  decide +kernel
/-- Cell 13 at j = 2599: u = 3235 + 2599*16384 = 42585251, B = 24529104658, arrivals 179/171. -/
theorem cell13_arrivals :
    iter 179 24529104658 = 1 ∧ iter 171 220761941921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24529104658 ↔ P 220761941921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 24529104658 = iter 178 220761941921 := by
  decide +kernel
/-- Cell 14 at j = 2599: u = 11427 + 2599*32768 = 85175459, B = 49061064466, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 49061064466 = 1 ∧ iter 191 441549580193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49061064466 ↔ P 441549580193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 44354729. -/
theorem cell14_meet : iter 64 49061064466 = iter 64 441549580193 := by
  decide +kernel
/-- Cell 16 at j = 2599: u = 27811 + 2599*131072 = 340683939, B = 196233948946, arrivals 109/109. -/
theorem cell16_arrivals :
    iter 109 196233948946 = 1 ∧ iter 109 1766105540513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196233948946 ↔ P 1766105540513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 291373859. -/
theorem cell16_meet : iter 30 196233948946 = iter 30 1766105540513 := by
  decide +kernel
/-- Cell 17 at j = 2599: u = 224419 + 2599*262144 = 681536675, B = 392565124882, arrivals 324/194. -/
theorem cell17_arrivals :
    iter 324 392565124882 = 1 ∧ iter 194 3533086123937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392565124882 ↔ P 3533086123937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 323, value 2. -/
theorem cell17_meet : iter 323 392565124882 = iter 323 3533086123937 := by
  decide +kernel
/-- Cell 18 at j = 2599: u = 93347 + 2599*524288 = 1362717859, B = 784925486866, arrivals 111/184. -/
theorem cell18_arrivals :
    iter 111 784925486866 = 1 ∧ iter 184 7064329381793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784925486866 ↔ P 7064329381793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 784925486866 ≠ iter k 7064329381793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2599: u = 409824419 + 2599*452984832 = 1177717402787, B = 678365224005394, arrivals 200/170. -/
theorem cell28_arrivals :
    iter 200 678365224005394 = 1 ∧ iter 170 6105287016048545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678365224005394 ↔ P 6105287016048545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 2. -/
theorem cell28_meet : iter 199 678365224005394 = iter 199 6105287016048545 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2599: [1, 6, 7, 8, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5988754 ≠ iter k 53898785 ∧
    iter k 191676178 ≠ iter k 1725085601 ∧
    iter k 383258386 ≠ iter k 3449325473 ∧
    iter k 766717714 ≠ iter k 6900459425 ∧
    iter k 6132494098 ≠ iter k 55192446881 ∧
    iter k 784925486866 ≠ iter k 7064329381793 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2599
