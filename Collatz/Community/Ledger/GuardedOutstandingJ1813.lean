set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1813.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1813, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1813 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1813.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1813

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










/-- Cell 0 at j = 1813: u = 0 + 1813*2 = 3626, B = 2088658, arrivals 118/148. -/
theorem cell0_arrivals :
    iter 118 2088658 = 1 ∧ iter 148 18797921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2088658 ↔ P 18797921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2088658 = iter 147 18797921 := by
  decide +kernel
/-- Cell 1 at j = 1813: u = 1 + 1813*4 = 7253, B = 4177810, arrivals 92/149. -/
theorem cell1_arrivals :
    iter 92 4177810 = 1 ∧ iter 149 37600289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4177810 ↔ P 37600289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4177810 ≠ iter k 37600289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1813: u = 7 + 1813*8 = 14511, B = 8358418, arrivals 123/150. -/
theorem cell2_arrivals :
    iter 123 8358418 = 1 ∧ iter 150 75225761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8358418 ↔ P 75225761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8358418 ≠ iter k 75225761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1813: u = 11 + 1813*16 = 29019, B = 16715026, arrivals 105/132. -/
theorem cell3_arrivals :
    iter 105 16715026 = 1 ∧ iter 132 150435233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16715026 ↔ P 150435233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16715026 ≠ iter k 150435233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1813: u = 19 + 1813*32 = 58035, B = 33428242, arrivals 198/144. -/
theorem cell4_arrivals :
    iter 198 33428242 = 1 ∧ iter 144 300854177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33428242 ↔ P 300854177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 197, value 2. -/
theorem cell4_meet : iter 197 33428242 = iter 197 300854177 := by
  decide +kernel
/-- Cell 5 at j = 1813: u = 3 + 1813*64 = 116035, B = 66836242, arrivals 126/142. -/
theorem cell5_arrivals :
    iter 126 66836242 = 1 ∧ iter 142 601526177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66836242 ↔ P 601526177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 66836242 = iter 141 601526177 := by
  decide +kernel
/-- Cell 6 at j = 1813: u = 99 + 1813*128 = 232163, B = 133725970, arrivals 127/154. -/
theorem cell6_arrivals :
    iter 127 133725970 = 1 ∧ iter 154 1203533729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133725970 ↔ P 1203533729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133725970 ≠ iter k 1203533729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1813: u = 35 + 1813*256 = 464163, B = 267357970, arrivals 201/193. -/
theorem cell7_arrivals :
    iter 201 267357970 = 1 ∧ iter 193 2406221729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267357970 ↔ P 2406221729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 267357970 = iter 200 2406221729 := by
  decide +kernel
/-- Cell 8 at j = 1813: u = 419 + 1813*512 = 928675, B = 534916882, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 534916882 = 1 ∧ iter 110 4814251937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534916882 ↔ P 4814251937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 22592288. -/
theorem cell8_meet : iter 22 534916882 = iter 22 4814251937 := by
  decide +kernel
/-- Cell 9 at j = 1813: u = 675 + 1813*1024 = 1857187, B = 1069739794, arrivals 203/100. -/
theorem cell9_arrivals :
    iter 203 1069739794 = 1 ∧ iter 100 9627658145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069739794 ↔ P 9627658145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1069739794 ≠ iter k 9627658145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1813: u = 163 + 1813*2048 = 3713187, B = 2138795794, arrivals 158/185. -/
theorem cell10_arrivals :
    iter 158 2138795794 = 1 ∧ iter 185 19249162145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2138795794 ↔ P 19249162145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2138795794 ≠ iter k 19249162145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1813: u = 1187 + 1813*4096 = 7427235, B = 4278087442, arrivals 132/159. -/
theorem cell11_arrivals :
    iter 132 4278087442 = 1 ∧ iter 159 38502786977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4278087442 ↔ P 38502786977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4278087442 ≠ iter k 38502786977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1813: u = 7331 + 1813*8192 = 14859427, B = 8559030034, arrivals 160/206. -/
theorem cell12_arrivals :
    iter 160 8559030034 = 1 ∧ iter 206 77031270305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8559030034 ↔ P 77031270305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 8559030034 = iter 205 77031270305 := by
  decide +kernel
/-- Cell 13 at j = 1813: u = 3235 + 1813*16384 = 29707427, B = 17111478034, arrivals 134/161. -/
theorem cell13_arrivals :
    iter 134 17111478034 = 1 ∧ iter 161 154003302305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17111478034 ↔ P 154003302305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17111478034 ≠ iter k 154003302305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1813: u = 11427 + 1813*32768 = 59419811, B = 34225811218, arrivals 189/189. -/
theorem cell14_arrivals :
    iter 189 34225811218 = 1 ∧ iter 189 308032300961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34225811218 ↔ P 308032300961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 1302447620. -/
theorem cell14_meet : iter 38 34225811218 = iter 38 308032300961 := by
  decide +kernel
/-- Cell 16 at j = 1813: u = 27811 + 1813*131072 = 237661347, B = 136892935954, arrivals 134/202. -/
theorem cell16_arrivals :
    iter 134 136892935954 = 1 ∧ iter 202 1232036423585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136892935954 ↔ P 1232036423585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 136892935954 = iter 201 1232036423585 := by
  decide +kernel
/-- Cell 17 at j = 1813: u = 224419 + 1813*262144 = 475491491, B = 273883098898, arrivals 192/211. -/
theorem cell17_arrivals :
    iter 192 273883098898 = 1 ∧ iter 211 2464947890081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273883098898 ↔ P 2464947890081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 273883098898 ≠ iter k 2464947890081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1813: u = 93347 + 1813*524288 = 950627491, B = 547561434898, arrivals 166/223. -/
theorem cell18_arrivals :
    iter 166 547561434898 = 1 ∧ iter 223 4928052914081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547561434898 ↔ P 4928052914081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 547561434898 ≠ iter k 4928052914081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1813: u = 409824419 + 1813*452984832 = 821671324835, B = 473282683105042, arrivals 274/209. -/
theorem cell28_arrivals :
    iter 274 473282683105042 = 1 ∧ iter 209 4259544147945377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473282683105042 ↔ P 4259544147945377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 473282683105042 ≠ iter k 4259544147945377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1813: [1, 2, 3, 6, 9, 10, 11, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4177810 ≠ iter k 37600289 ∧
    iter k 8358418 ≠ iter k 75225761 ∧
    iter k 16715026 ≠ iter k 150435233 ∧
    iter k 133725970 ≠ iter k 1203533729 ∧
    iter k 1069739794 ≠ iter k 9627658145 ∧
    iter k 2138795794 ≠ iter k 19249162145 ∧
    iter k 4278087442 ≠ iter k 38502786977 ∧
    iter k 17111478034 ≠ iter k 154003302305 ∧
    iter k 273883098898 ≠ iter k 2464947890081 ∧
    iter k 547561434898 ≠ iter k 4928052914081 ∧
    iter k 473282683105042 ≠ iter k 4259544147945377 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1813
