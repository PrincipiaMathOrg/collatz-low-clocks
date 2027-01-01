set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3240.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3240, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3240 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3240.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3240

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










/-- Cell 0 at j = 3240: u = 0 + 3240*2 = 6480, B = 3732562, arrivals 76/122. -/
theorem cell0_arrivals :
    iter 76 3732562 = 1 ∧ iter 122 33593057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3732562 ↔ P 33593057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3732562 = iter 121 33593057 := by
  decide +kernel
/-- Cell 1 at j = 3240: u = 1 + 3240*4 = 12961, B = 7465618, arrivals 218/123. -/
theorem cell1_arrivals :
    iter 218 7465618 = 1 ∧ iter 123 67190561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7465618 ↔ P 67190561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7465618 ≠ iter k 67190561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3240: u = 7 + 3240*8 = 25927, B = 14934034, arrivals 181/200. -/
theorem cell2_arrivals :
    iter 181 14934034 = 1 ∧ iter 200 134406305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14934034 ↔ P 134406305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14934034 ≠ iter k 134406305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3240: u = 11 + 3240*16 = 51851, B = 29866258, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 29866258 = 1 ∧ iter 155 268796321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29866258 ↔ P 268796321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 189425. -/
theorem cell3_meet : iter 39 29866258 = iter 39 268796321 := by
  decide +kernel
/-- Cell 4 at j = 3240: u = 19 + 3240*32 = 103699, B = 59730706, arrivals 156/202. -/
theorem cell4_arrivals :
    iter 156 59730706 = 1 ∧ iter 202 537576353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59730706 ↔ P 537576353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 59730706 = iter 201 537576353 := by
  decide +kernel
/-- Cell 5 at j = 3240: u = 3 + 3240*64 = 207363, B = 119441170, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 119441170 = 1 ∧ iter 127 1074970529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119441170 ↔ P 1074970529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 8512787. -/
theorem cell5_meet : iter 26 119441170 = iter 26 1074970529 := by
  decide +kernel
/-- Cell 6 at j = 3240: u = 99 + 3240*128 = 414819, B = 238935826, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 238935826 = 1 ∧ iter 158 2150422433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238935826 ↔ P 2150422433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 98, value 182. -/
theorem cell6_meet : iter 98 238935826 = iter 98 2150422433 := by
  decide +kernel
/-- Cell 7 at j = 3240: u = 35 + 3240*256 = 829475, B = 477777682, arrivals 354/354. -/
theorem cell7_arrivals :
    iter 354 477777682 = 1 ∧ iter 354 4299999137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477777682 ↔ P 4299999137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47831717. -/
theorem cell7_meet : iter 16 477777682 = iter 16 4299999137 := by
  decide +kernel
/-- Cell 8 at j = 3240: u = 419 + 3240*512 = 1659299, B = 955756306, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 955756306 = 1 ∧ iter 160 8601806753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955756306 ↔ P 8601806753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 71762663. -/
theorem cell8_meet : iter 18 955756306 = iter 18 8601806753 := by
  decide +kernel
/-- Cell 9 at j = 3240: u = 675 + 3240*1024 = 3318435, B = 1911418642, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1911418642 = 1 ∧ iter 161 17202767777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1911418642 ↔ P 17202767777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 28736066. -/
theorem cell9_meet : iter 33 1911418642 = iter 33 17202767777 := by
  decide +kernel
/-- Cell 10 at j = 3240: u = 163 + 3240*2048 = 6635683, B = 3822153490, arrivals 86/132. -/
theorem cell10_arrivals :
    iter 86 3822153490 = 1 ∧ iter 132 34399381409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3822153490 ↔ P 34399381409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 3822153490 = iter 131 34399381409 := by
  decide +kernel
/-- Cell 11 at j = 3240: u = 1187 + 3240*4096 = 13272227, B = 7644802834, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 7644802834 = 1 ∧ iter 117 68803225505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7644802834 ↔ P 68803225505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 102161027. -/
theorem cell11_meet : iter 30 7644802834 = iter 30 68803225505 := by
  decide +kernel
/-- Cell 12 at j = 3240: u = 7331 + 3240*8192 = 26549411, B = 15292460818, arrivals 191/107. -/
theorem cell12_arrivals :
    iter 191 15292460818 = 1 ∧ iter 107 137632147361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15292460818 ↔ P 137632147361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15292460818 = iter 190 137632147361 := by
  decide +kernel
/-- Cell 13 at j = 3240: u = 3235 + 3240*16384 = 53087395, B = 30578339602, arrivals 146/165. -/
theorem cell13_arrivals :
    iter 146 30578339602 = 1 ∧ iter 165 275205056417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30578339602 ↔ P 275205056417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30578339602 ≠ iter k 275205056417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3240: u = 11427 + 3240*32768 = 106179747, B = 61159534354, arrivals 188/193. -/
theorem cell14_arrivals :
    iter 188 61159534354 = 1 ∧ iter 193 550435809185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61159534354 ↔ P 550435809185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61159534354 ≠ iter k 550435809185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3240: u = 27811 + 3240*131072 = 424701091, B = 244627828498, arrivals 149/138. -/
theorem cell16_arrivals :
    iter 149 244627828498 = 1 ∧ iter 138 2201650456481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244627828498 ↔ P 2201650456481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 244627828498 ≠ iter k 2201650456481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3240: u = 224419 + 3240*262144 = 849570979, B = 489352883986, arrivals 215/191. -/
theorem cell17_arrivals :
    iter 215 489352883986 = 1 ∧ iter 191 4404175955873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489352883986 ↔ P 4404175955873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 489352883986 = iter 214 4404175955873 := by
  decide +kernel
/-- Cell 18 at j = 3240: u = 93347 + 3240*524288 = 1698786467, B = 978501005074, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 978501005074 = 1 ∧ iter 151 8806509045665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978501005074 ↔ P 8806509045665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 28442. -/
theorem cell18_meet : iter 71 978501005074 = iter 71 8806509045665 := by
  decide +kernel
/-- Cell 28 at j = 3240: u = 409824419 + 3240*452984832 = 1468080680099, B = 845614471737106, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 845614471737106 = 1 ∧ iter 267 7610530245633953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845614471737106 ↔ P 7610530245633953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 83800709642. -/
theorem cell28_meet : iter 45 845614471737106 = iter 45 7610530245633953 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3240: [1, 2, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7465618 ≠ iter k 67190561 ∧
    iter k 14934034 ≠ iter k 134406305 ∧
    iter k 30578339602 ≠ iter k 275205056417 ∧
    iter k 61159534354 ≠ iter k 550435809185 ∧
    iter k 244627828498 ≠ iter k 2201650456481 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3240
