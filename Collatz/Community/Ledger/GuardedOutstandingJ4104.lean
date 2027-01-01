set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4104.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4104, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4104 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4104.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4104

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










/-- Cell 0 at j = 4104: u = 0 + 4104*2 = 8208, B = 4727890, arrivals 89/165. -/
theorem cell0_arrivals :
    iter 89 4727890 = 1 ∧ iter 165 42551009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4727890 ↔ P 42551009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4727890 = iter 164 42551009 := by
  decide +kernel
/-- Cell 1 at j = 4104: u = 1 + 4104*4 = 16417, B = 9456274, arrivals 63/120. -/
theorem cell1_arrivals :
    iter 63 9456274 = 1 ∧ iter 120 85106465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9456274 ↔ P 85106465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9456274 ≠ iter k 85106465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4104: u = 7 + 4104*8 = 32839, B = 18915346, arrivals 118/167. -/
theorem cell2_arrivals :
    iter 118 18915346 = 1 ∧ iter 167 170238113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18915346 ↔ P 170238113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18915346 ≠ iter k 170238113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4104: u = 11 + 4104*16 = 65675, B = 37828882, arrivals 103/214. -/
theorem cell3_arrivals :
    iter 103 37828882 = 1 ∧ iter 214 340459937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37828882 ↔ P 340459937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37828882 ≠ iter k 340459937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4104: u = 19 + 4104*32 = 131347, B = 75655954, arrivals 177/93. -/
theorem cell4_arrivals :
    iter 177 75655954 = 1 ∧ iter 93 680903585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75655954 ↔ P 680903585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 75655954 = iter 176 680903585 := by
  decide +kernel
/-- Cell 5 at j = 4104: u = 3 + 4104*64 = 262659, B = 151291666, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 151291666 = 1 ∧ iter 89 1361624993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151291666 ↔ P 1361624993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 5757338. -/
theorem cell5_meet : iter 38 151291666 = iter 38 1361624993 := by
  decide +kernel
/-- Cell 6 at j = 4104: u = 99 + 4104*128 = 525411, B = 302636818, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 302636818 = 1 ∧ iter 106 2723731361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302636818 ↔ P 2723731361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 64708409. -/
theorem cell6_meet : iter 26 302636818 = iter 26 2723731361 := by
  decide +kernel
/-- Cell 7 at j = 4104: u = 35 + 4104*256 = 1050659, B = 605179666, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 605179666 = 1 ∧ iter 96 5446616993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605179666 ↔ P 5446616993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60586301. -/
theorem cell7_meet : iter 16 605179666 = iter 16 5446616993 := by
  decide +kernel
/-- Cell 8 at j = 4104: u = 419 + 4104*512 = 2101667, B = 1210560274, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1210560274 = 1 ∧ iter 154 10895042465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210560274 ↔ P 10895042465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 90894539. -/
theorem cell8_meet : iter 18 1210560274 = iter 18 10895042465 := by
  decide +kernel
/-- Cell 9 at j = 4104: u = 675 + 4104*1024 = 4203171, B = 2421026578, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 2421026578 = 1 ∧ iter 93 21789239201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2421026578 ↔ P 21789239201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 51126194. -/
theorem cell9_meet : iter 23 2421026578 = iter 23 21789239201 := by
  decide +kernel
/-- Cell 10 at j = 4104: u = 163 + 4104*2048 = 8405155, B = 4841369362, arrivals 110/221. -/
theorem cell10_arrivals :
    iter 110 4841369362 = 1 ∧ iter 221 43572324257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4841369362 ↔ P 43572324257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4841369362 ≠ iter k 43572324257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4104: u = 1187 + 4104*4096 = 16811171, B = 9683234578, arrivals 130/95. -/
theorem cell11_arrivals :
    iter 130 9683234578 = 1 ∧ iter 95 87149111201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9683234578 ↔ P 87149111201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9683234578 ≠ iter k 87149111201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4104: u = 7331 + 4104*8192 = 33627299, B = 19369324306, arrivals 128/223. -/
theorem cell12_arrivals :
    iter 128 19369324306 = 1 ∧ iter 223 174323918753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19369324306 ↔ P 174323918753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19369324306 ≠ iter k 174323918753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4104: u = 3235 + 4104*16384 = 67243171, B = 38732066578, arrivals 132/289. -/
theorem cell13_arrivals :
    iter 132 38732066578 = 1 ∧ iter 289 348588599201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38732066578 ↔ P 348588599201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38732066578 ≠ iter k 348588599201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4104: u = 11427 + 4104*32768 = 134491299, B = 77466988306, arrivals 133/206. -/
theorem cell14_arrivals :
    iter 133 77466988306 = 1 ∧ iter 206 697202894753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77466988306 ↔ P 697202894753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77466988306 ≠ iter k 697202894753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4104: u = 27811 + 4104*131072 = 537947299, B = 309857644306, arrivals 100/135. -/
theorem cell16_arrivals :
    iter 100 309857644306 = 1 ∧ iter 135 2788718798753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309857644306 ↔ P 2788718798753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 309857644306 ≠ iter k 2788718798753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4104: u = 224419 + 4104*262144 = 1076063395, B = 619812515602, arrivals 255/201. -/
theorem cell17_arrivals :
    iter 255 619812515602 = 1 ∧ iter 201 5578312640417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619812515602 ↔ P 5578312640417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 619812515602 = iter 254 5578312640417 := by
  decide +kernel
/-- Cell 18 at j = 4104: u = 93347 + 4104*524288 = 2151771299, B = 1239420268306, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1239420268306 = 1 ∧ iter 137 11154782414753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239420268306 ↔ P 11154782414753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 8309558. -/
theorem cell18_meet : iter 79 1239420268306 = iter 79 11154782414753 := by
  decide +kernel
/-- Cell 28 at j = 4104: u = 409824419 + 4104*452984832 = 1859459574947, B = 1071048715169554, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 1071048715169554 = 1 ∧ iter 191 9639438436525985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071048715169554 ↔ P 9639438436525985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 2692773155. -/
theorem cell28_meet : iter 82 1071048715169554 = iter 82 9639438436525985 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4104: [1, 2, 3, 10, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9456274 ≠ iter k 85106465 ∧
    iter k 18915346 ≠ iter k 170238113 ∧
    iter k 37828882 ≠ iter k 340459937 ∧
    iter k 4841369362 ≠ iter k 43572324257 ∧
    iter k 9683234578 ≠ iter k 87149111201 ∧
    iter k 19369324306 ≠ iter k 174323918753 ∧
    iter k 38732066578 ≠ iter k 348588599201 ∧
    iter k 77466988306 ≠ iter k 697202894753 ∧
    iter k 309857644306 ≠ iter k 2788718798753 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4104
