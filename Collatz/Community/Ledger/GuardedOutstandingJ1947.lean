set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1947.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1947, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1947 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1947.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1947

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










/-- Cell 0 at j = 1947: u = 0 + 1947*2 = 3894, B = 2243026, arrivals 137/99. -/
theorem cell0_arrivals :
    iter 137 2243026 = 1 ∧ iter 99 20187233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2243026 ↔ P 20187233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2243026 = iter 136 20187233 := by
  decide +kernel
/-- Cell 1 at j = 1947: u = 1 + 1947*4 = 7789, B = 4486546, arrivals 81/92. -/
theorem cell1_arrivals :
    iter 81 4486546 = 1 ∧ iter 92 40378913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4486546 ↔ P 40378913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4486546 ≠ iter k 40378913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1947: u = 7 + 1947*8 = 15583, B = 8975890, arrivals 82/112. -/
theorem cell2_arrivals :
    iter 82 8975890 = 1 ∧ iter 112 80783009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8975890 ↔ P 80783009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 8975890 = iter 111 80783009 := by
  decide +kernel
/-- Cell 3 at j = 1947: u = 11 + 1947*16 = 31163, B = 17949970, arrivals 162/167. -/
theorem cell3_arrivals :
    iter 162 17949970 = 1 ∧ iter 167 161549729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17949970 ↔ P 161549729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17949970 ≠ iter k 161549729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1947: u = 19 + 1947*32 = 62323, B = 35898130, arrivals 84/168. -/
theorem cell4_arrivals :
    iter 84 35898130 = 1 ∧ iter 168 323083169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35898130 ↔ P 323083169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 167, value 2. -/
theorem cell4_meet : iter 167 35898130 = iter 167 323083169 := by
  decide +kernel
/-- Cell 5 at j = 1947: u = 3 + 1947*64 = 124611, B = 71776018, arrivals 104/188. -/
theorem cell5_arrivals :
    iter 104 71776018 = 1 ∧ iter 188 645984161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71776018 ↔ P 645984161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 187, value 2. -/
theorem cell5_meet : iter 187 71776018 = iter 187 645984161 := by
  decide +kernel
/-- Cell 6 at j = 1947: u = 99 + 1947*128 = 249315, B = 143605522, arrivals 208/170. -/
theorem cell6_arrivals :
    iter 208 143605522 = 1 ∧ iter 170 1292449697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143605522 ↔ P 1292449697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 207, value 2. -/
theorem cell6_meet : iter 207 143605522 = iter 207 1292449697 := by
  decide +kernel
/-- Cell 7 at j = 1947: u = 35 + 1947*256 = 498467, B = 287117074, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 287117074 = 1 ∧ iter 166 2584053665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287117074 ↔ P 2584053665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 546923. -/
theorem cell7_meet : iter 55 287117074 = iter 55 2584053665 := by
  decide +kernel
/-- Cell 8 at j = 1947: u = 419 + 1947*512 = 997283, B = 574435090, arrivals 191/99. -/
theorem cell8_arrivals :
    iter 191 574435090 = 1 ∧ iter 99 5169915809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574435090 ↔ P 5169915809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 190, value 2. -/
theorem cell8_meet : iter 190 574435090 = iter 190 5169915809 := by
  decide +kernel
/-- Cell 9 at j = 1947: u = 675 + 1947*1024 = 1994403, B = 1148776210, arrivals 89/154. -/
theorem cell9_arrivals :
    iter 89 1148776210 = 1 ∧ iter 154 10338985889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148776210 ↔ P 10338985889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1148776210 ≠ iter k 10338985889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1947: u = 163 + 1947*2048 = 3987619, B = 2296868626, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 2296868626 = 1 ∧ iter 109 20671817633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2296868626 ↔ P 20671817633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 809318. -/
theorem cell10_meet : iter 40 2296868626 = iter 40 20671817633 := by
  decide +kernel
/-- Cell 11 at j = 1947: u = 1187 + 1947*4096 = 7976099, B = 4594233106, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 4594233106 = 1 ∧ iter 170 41348097953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4594233106 ↔ P 41348097953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 1505. -/
theorem cell11_meet : iter 142 4594233106 = iter 142 41348097953 := by
  decide +kernel
/-- Cell 12 at j = 1947: u = 7331 + 1947*8192 = 15957155, B = 9191321362, arrivals 176/111. -/
theorem cell12_arrivals :
    iter 176 9191321362 = 1 ∧ iter 111 82721892257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9191321362 ↔ P 82721892257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9191321362 ≠ iter k 82721892257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1947: u = 3235 + 1947*16384 = 31902883, B = 18376060690, arrivals 172/112. -/
theorem cell13_arrivals :
    iter 172 18376060690 = 1 ∧ iter 112 165384546209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18376060690 ↔ P 165384546209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 18376060690 = iter 171 165384546209 := by
  decide +kernel
/-- Cell 14 at j = 1947: u = 11427 + 1947*32768 = 63810723, B = 36754976530, arrivals 113/243. -/
theorem cell14_arrivals :
    iter 113 36754976530 = 1 ∧ iter 243 330794788769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36754976530 ↔ P 330794788769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 242, value 2. -/
theorem cell14_meet : iter 242 36754976530 = iter 242 330794788769 := by
  decide +kernel
/-- Cell 16 at j = 1947: u = 27811 + 1947*131072 = 255224995, B = 147009597202, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 147009597202 = 1 ∧ iter 172 1323086374817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147009597202 ↔ P 1323086374817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 291045485. -/
theorem cell16_meet : iter 28 147009597202 = iter 28 1323086374817 := by
  decide +kernel
/-- Cell 17 at j = 1947: u = 224419 + 1947*262144 = 510618787, B = 294116421394, arrivals 200/311. -/
theorem cell17_arrivals :
    iter 200 294116421394 = 1 ∧ iter 311 2647047792545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294116421394 ↔ P 2647047792545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 294116421394 ≠ iter k 2647047792545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1947: u = 93347 + 1947*524288 = 1020882083, B = 588028079890, arrivals 93/193. -/
theorem cell18_arrivals :
    iter 93 588028079890 = 1 ∧ iter 193 5292252719009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588028079890 ↔ P 5292252719009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 588028079890 = iter 192 5292252719009 := by
  decide +kernel
/-- Cell 28 at j = 1947: u = 409824419 + 1947*452984832 = 882371292323, B = 508245864378130, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 508245864378130 = 1 ∧ iter 271 4574212779403169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508245864378130 ↔ P 4574212779403169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 2393181092. -/
theorem cell28_meet : iter 70 508245864378130 = iter 70 4574212779403169 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1947: [1, 3, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4486546 ≠ iter k 40378913 ∧
    iter k 17949970 ≠ iter k 161549729 ∧
    iter k 1148776210 ≠ iter k 10338985889 ∧
    iter k 9191321362 ≠ iter k 82721892257 ∧
    iter k 294116421394 ≠ iter k 2647047792545 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1947
