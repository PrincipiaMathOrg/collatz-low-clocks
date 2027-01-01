set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3955.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3955, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3955 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3955.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3955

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










/-- Cell 0 at j = 3955: u = 0 + 3955*2 = 7910, B = 4556242, arrivals 81/157. -/
theorem cell0_arrivals :
    iter 81 4556242 = 1 ∧ iter 157 41006177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4556242 ↔ P 41006177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4556242 = iter 156 41006177 := by
  decide +kernel
/-- Cell 1 at j = 3955: u = 1 + 3955*4 = 15821, B = 9112978, arrivals 147/142. -/
theorem cell1_arrivals :
    iter 147 9112978 = 1 ∧ iter 142 82016801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9112978 ↔ P 82016801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9112978 ≠ iter k 82016801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3955: u = 7 + 3955*8 = 31647, B = 18228754, arrivals 94/129. -/
theorem cell2_arrivals :
    iter 94 18228754 = 1 ∧ iter 129 164058785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18228754 ↔ P 164058785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18228754 ≠ iter k 164058785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3955: u = 11 + 3955*16 = 63291, B = 36455698, arrivals 130/168. -/
theorem cell3_arrivals :
    iter 130 36455698 = 1 ∧ iter 168 328101281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36455698 ↔ P 328101281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 36455698 = iter 167 328101281 := by
  decide +kernel
/-- Cell 4 at j = 3955: u = 19 + 3955*32 = 126579, B = 72909586, arrivals 150/234. -/
theorem cell4_arrivals :
    iter 150 72909586 = 1 ∧ iter 234 656186273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72909586 ↔ P 656186273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 233, value 2. -/
theorem cell4_meet : iter 233 72909586 = iter 233 656186273 := by
  decide +kernel
/-- Cell 5 at j = 3955: u = 3 + 3955*64 = 253123, B = 145798930, arrivals 113/235. -/
theorem cell5_arrivals :
    iter 113 145798930 = 1 ∧ iter 235 1312190369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145798930 ↔ P 1312190369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 234, value 2. -/
theorem cell5_meet : iter 234 145798930 = iter 234 1312190369 := by
  decide +kernel
/-- Cell 6 at j = 3955: u = 99 + 3955*128 = 506339, B = 291651346, arrivals 63/147. -/
theorem cell6_arrivals :
    iter 63 291651346 = 1 ∧ iter 147 2624862113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291651346 ↔ P 2624862113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 291651346 = iter 146 2624862113 := by
  decide +kernel
/-- Cell 7 at j = 3955: u = 35 + 3955*256 = 1012515, B = 583208722, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 583208722 = 1 ∧ iter 172 5248878497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583208722 ↔ P 5248878497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 197055200. -/
theorem cell7_meet : iter 19 583208722 = iter 19 5248878497 := by
  decide +kernel
/-- Cell 8 at j = 3955: u = 419 + 3955*512 = 2025379, B = 1166618386, arrivals 116/165. -/
theorem cell8_arrivals :
    iter 116 1166618386 = 1 ∧ iter 165 10499565473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166618386 ↔ P 10499565473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1166618386 ≠ iter k 10499565473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3955: u = 675 + 3955*1024 = 4050595, B = 2333142802, arrivals 117/166. -/
theorem cell9_arrivals :
    iter 117 2333142802 = 1 ∧ iter 166 20998285217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2333142802 ↔ P 20998285217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2333142802 ≠ iter k 20998285217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3955: u = 163 + 3955*2048 = 8100003, B = 4665601810, arrivals 183/137. -/
theorem cell10_arrivals :
    iter 183 4665601810 = 1 ∧ iter 137 41990416289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4665601810 ↔ P 41990416289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4665601810 = iter 182 41990416289 := by
  decide +kernel
/-- Cell 11 at j = 3955: u = 1187 + 3955*4096 = 16200867, B = 9331699474, arrivals 184/241. -/
theorem cell11_arrivals :
    iter 184 9331699474 = 1 ∧ iter 241 83985295265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9331699474 ↔ P 83985295265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9331699474 ≠ iter k 83985295265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3955: u = 7331 + 3955*8192 = 32406691, B = 18666254098, arrivals 120/185. -/
theorem cell12_arrivals :
    iter 120 18666254098 = 1 ∧ iter 185 167996286881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18666254098 ↔ P 167996286881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18666254098 ≠ iter k 167996286881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3955: u = 3235 + 3955*16384 = 64801955, B = 37325926162, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 37325926162 = 1 ∧ iter 140 335933335457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37325926162 ↔ P 335933335457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 68411432. -/
theorem cell13_meet : iter 82 37325926162 = iter 82 335933335457 := by
  decide +kernel
/-- Cell 14 at j = 3955: u = 11427 + 3955*32768 = 129608867, B = 74654707474, arrivals 244/171. -/
theorem cell14_arrivals :
    iter 244 74654707474 = 1 ∧ iter 171 671892367265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74654707474 ↔ P 671892367265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74654707474 ≠ iter k 671892367265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3955: u = 27811 + 3955*131072 = 518417571, B = 298608520978, arrivals 246/246. -/
theorem cell16_arrivals :
    iter 246 298608520978 = 1 ∧ iter 246 2687476688801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298608520978 ↔ P 2687476688801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1995221666. -/
theorem cell16_meet : iter 31 298608520978 = iter 31 2687476688801 := by
  decide +kernel
/-- Cell 17 at j = 3955: u = 224419 + 3955*262144 = 1037003939, B = 597314268946, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 597314268946 = 1 ∧ iter 174 5375828420513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597314268946 ↔ P 5375828420513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 20. -/
theorem cell17_meet : iter 168 597314268946 = iter 168 5375828420513 := by
  decide +kernel
/-- Cell 18 at j = 3955: u = 93347 + 3955*524288 = 2073652387, B = 1194423774994, arrivals 248/248. -/
theorem cell18_arrivals :
    iter 248 1194423774994 = 1 ∧ iter 248 10749813974945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194423774994 ↔ P 10749813974945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 32031533. -/
theorem cell18_meet : iter 77 1194423774994 = iter 77 10749813974945 := by
  decide +kernel
/-- Cell 28 at j = 3955: u = 409824419 + 3955*452984832 = 1791964834979, B = 1032171744947986, arrivals 196/253. -/
theorem cell28_arrivals :
    iter 196 1032171744947986 = 1 ∧ iter 253 9289545704531873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032171744947986 ↔ P 9289545704531873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1032171744947986 ≠ iter k 9289545704531873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3955: [1, 2, 8, 9, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9112978 ≠ iter k 82016801 ∧
    iter k 18228754 ≠ iter k 164058785 ∧
    iter k 1166618386 ≠ iter k 10499565473 ∧
    iter k 2333142802 ≠ iter k 20998285217 ∧
    iter k 9331699474 ≠ iter k 83985295265 ∧
    iter k 18666254098 ≠ iter k 167996286881 ∧
    iter k 74654707474 ≠ iter k 671892367265 ∧
    iter k 1032171744947986 ≠ iter k 9289545704531873 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3955
