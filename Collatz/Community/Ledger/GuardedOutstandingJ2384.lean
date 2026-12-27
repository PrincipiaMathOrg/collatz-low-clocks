set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2384.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2384, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2384 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2384.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2384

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










/-- Cell 0 at j = 2384: u = 0 + 2384*2 = 4768, B = 2746450, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 2746450 = 1 ∧ iter 131 24718049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2746450 ↔ P 24718049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 47. -/
theorem cell0_meet : iter 65 2746450 = iter 65 24718049 := by
  decide +kernel
/-- Cell 1 at j = 2384: u = 1 + 2384*4 = 9537, B = 5493394, arrivals 140/113. -/
theorem cell1_arrivals :
    iter 140 5493394 = 1 ∧ iter 113 49440545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5493394 ↔ P 49440545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5493394 ≠ iter k 49440545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2384: u = 7 + 2384*8 = 19079, B = 10989586, arrivals 133/141. -/
theorem cell2_arrivals :
    iter 133 10989586 = 1 ∧ iter 141 98906273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10989586 ↔ P 98906273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 10989586 = iter 140 98906273 := by
  decide +kernel
/-- Cell 3 at j = 2384: u = 11 + 2384*16 = 38155, B = 21977362, arrivals 80/142. -/
theorem cell3_arrivals :
    iter 80 21977362 = 1 ∧ iter 142 197796257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21977362 ↔ P 197796257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 21977362 = iter 141 197796257 := by
  decide +kernel
/-- Cell 4 at j = 2384: u = 19 + 2384*32 = 76307, B = 43952914, arrivals 146/143. -/
theorem cell4_arrivals :
    iter 146 43952914 = 1 ∧ iter 143 395576225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43952914 ↔ P 395576225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43952914 ≠ iter k 395576225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2384: u = 3 + 2384*64 = 152579, B = 87885586, arrivals 220/220. -/
theorem cell5_arrivals :
    iter 220 87885586 = 1 ∧ iter 220 790970273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87885586 ↔ P 790970273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 389. -/
theorem cell5_meet : iter 143 87885586 = iter 143 790970273 := by
  decide +kernel
/-- Cell 6 at j = 2384: u = 99 + 2384*128 = 305251, B = 175824658, arrivals 145/148. -/
theorem cell6_arrivals :
    iter 145 175824658 = 1 ∧ iter 148 1582421921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175824658 ↔ P 1582421921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 175824658 ≠ iter k 1582421921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2384: u = 35 + 2384*256 = 610339, B = 351555346, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 351555346 = 1 ∧ iter 146 3163998113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351555346 ↔ P 3163998113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35195231. -/
theorem cell7_meet : iter 16 351555346 = iter 16 3163998113 := by
  decide +kernel
/-- Cell 8 at j = 2384: u = 419 + 2384*512 = 1221027, B = 703311634, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 703311634 = 1 ∧ iter 166 6329804705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703311634 ↔ P 6329804705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 52807934. -/
theorem cell8_meet : iter 18 703311634 = iter 18 6329804705 := by
  decide +kernel
/-- Cell 9 at j = 2384: u = 675 + 2384*1024 = 2441891, B = 1406529298, arrivals 208/105. -/
theorem cell9_arrivals :
    iter 208 1406529298 = 1 ∧ iter 105 12658763681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1406529298 ↔ P 12658763681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1406529298 ≠ iter k 12658763681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2384: u = 163 + 2384*2048 = 4882595, B = 2812374802, arrivals 149/206. -/
theorem cell10_arrivals :
    iter 149 2812374802 = 1 ∧ iter 206 25311373217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2812374802 ↔ P 25311373217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2812374802 ≠ iter k 25311373217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2384: u = 1187 + 2384*4096 = 9766051, B = 5625245458, arrivals 150/207. -/
theorem cell11_arrivals :
    iter 150 5625245458 = 1 ∧ iter 207 50627209121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5625245458 ↔ P 50627209121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5625245458 ≠ iter k 50627209121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2384: u = 7331 + 2384*8192 = 19537059, B = 11253346066, arrivals 143/265. -/
theorem cell12_arrivals :
    iter 143 11253346066 = 1 ∧ iter 265 101280114593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11253346066 ↔ P 101280114593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 264, value 2. -/
theorem cell12_meet : iter 264 11253346066 = iter 264 101280114593 := by
  decide +kernel
/-- Cell 13 at j = 2384: u = 3235 + 2384*16384 = 39062691, B = 22500110098, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 22500110098 = 1 ∧ iter 182 202500990881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22500110098 ↔ P 202500990881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 182. -/
theorem cell13_meet : iter 122 22500110098 = iter 122 202500990881 := by
  decide +kernel
/-- Cell 14 at j = 2384: u = 11427 + 2384*32768 = 78130339, B = 45003075346, arrivals 156/229. -/
theorem cell14_arrivals :
    iter 156 45003075346 = 1 ∧ iter 229 405027678113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45003075346 ↔ P 405027678113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45003075346 ≠ iter k 405027678113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2384: u = 27811 + 2384*131072 = 312503459, B = 180001992466, arrivals 158/174. -/
theorem cell16_arrivals :
    iter 158 180001992466 = 1 ∧ iter 174 1620017932193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180001992466 ↔ P 1620017932193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 180001992466 = iter 173 1620017932193 := by
  decide +kernel
/-- Cell 17 at j = 2384: u = 224419 + 2384*262144 = 625175715, B = 360101211922, arrivals 232/129. -/
theorem cell17_arrivals :
    iter 232 360101211922 = 1 ∧ iter 129 3240910907297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360101211922 ↔ P 3240910907297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 360101211922 ≠ iter k 3240910907297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2384: u = 93347 + 2384*524288 = 1249995939, B = 719997660946, arrivals 149/233. -/
theorem cell18_arrivals :
    iter 149 719997660946 = 1 ∧ iter 233 6479978948513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719997660946 ↔ P 6479978948513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 719997660946 = iter 232 6479978948513 := by
  decide +kernel
/-- Cell 28 at j = 2384: u = 409824419 + 2384*452984832 = 1080325663907, B = 622267582410514, arrivals 295/238. -/
theorem cell28_arrivals :
    iter 295 622267582410514 = 1 ∧ iter 238 5600408241694625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622267582410514 ↔ P 5600408241694625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 622267582410514 ≠ iter k 5600408241694625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2384: [1, 4, 6, 9, 10, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5493394 ≠ iter k 49440545 ∧
    iter k 43952914 ≠ iter k 395576225 ∧
    iter k 175824658 ≠ iter k 1582421921 ∧
    iter k 1406529298 ≠ iter k 12658763681 ∧
    iter k 2812374802 ≠ iter k 25311373217 ∧
    iter k 5625245458 ≠ iter k 50627209121 ∧
    iter k 45003075346 ≠ iter k 405027678113 ∧
    iter k 360101211922 ≠ iter k 3240910907297 ∧
    iter k 622267582410514 ≠ iter k 5600408241694625 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2384
