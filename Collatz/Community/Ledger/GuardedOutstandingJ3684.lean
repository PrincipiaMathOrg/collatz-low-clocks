set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3684.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3684, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3684 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3684.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3684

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










/-- Cell 0 at j = 3684: u = 0 + 3684*2 = 7368, B = 4244050, arrivals 130/149. -/
theorem cell0_arrivals :
    iter 130 4244050 = 1 ∧ iter 149 38196449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4244050 ↔ P 38196449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4244050 ≠ iter k 38196449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3684: u = 1 + 3684*4 = 14737, B = 8488594, arrivals 74/139. -/
theorem cell1_arrivals :
    iter 74 8488594 = 1 ∧ iter 139 76397345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8488594 ↔ P 76397345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8488594 ≠ iter k 76397345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3684: u = 7 + 3684*8 = 29479, B = 16979986, arrivals 75/140. -/
theorem cell2_arrivals :
    iter 75 16979986 = 1 ∧ iter 140 152819873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16979986 ↔ P 152819873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16979986 ≠ iter k 152819873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3684: u = 11 + 3684*16 = 58955, B = 33958162, arrivals 160/141. -/
theorem cell3_arrivals :
    iter 160 33958162 = 1 ∧ iter 141 305623457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33958162 ↔ P 305623457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33958162 ≠ iter k 305623457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3684: u = 19 + 3684*32 = 117907, B = 67914514, arrivals 180/77. -/
theorem cell4_arrivals :
    iter 180 67914514 = 1 ∧ iter 77 611230625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67914514 ↔ P 611230625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67914514 ≠ iter k 611230625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3684: u = 3 + 3684*64 = 235779, B = 135808786, arrivals 135/154. -/
theorem cell5_arrivals :
    iter 135 135808786 = 1 ∧ iter 154 1222279073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135808786 ↔ P 1222279073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135808786 ≠ iter k 1222279073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3684: u = 99 + 3684*128 = 471651, B = 271671058, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 271671058 = 1 ∧ iter 155 2445039521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271671058 ↔ P 2445039521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 2042138. -/
theorem cell6_meet : iter 34 271671058 = iter 34 2445039521 := by
  decide +kernel
/-- Cell 7 at j = 3684: u = 35 + 3684*256 = 943139, B = 543248146, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 543248146 = 1 ∧ iter 110 4889233313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543248146 ↔ P 4889233313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54386156. -/
theorem cell7_meet : iter 16 543248146 = iter 16 4889233313 := by
  decide +kernel
/-- Cell 8 at j = 3684: u = 419 + 3684*512 = 1886627, B = 1086697234, arrivals 138/146. -/
theorem cell8_arrivals :
    iter 138 1086697234 = 1 ∧ iter 146 9780275105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086697234 ↔ P 9780275105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1086697234 = iter 145 9780275105 := by
  decide +kernel
/-- Cell 9 at j = 3684: u = 675 + 3684*1024 = 3773091, B = 2173300498, arrivals 85/131. -/
theorem cell9_arrivals :
    iter 85 2173300498 = 1 ∧ iter 131 19559704481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2173300498 ↔ P 19559704481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 2173300498 = iter 130 19559704481 := by
  decide +kernel
/-- Cell 10 at j = 3684: u = 163 + 3684*2048 = 7544995, B = 4345917202, arrivals 140/132. -/
theorem cell10_arrivals :
    iter 140 4345917202 = 1 ∧ iter 132 39113254817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4345917202 ↔ P 39113254817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4345917202 = iter 139 39113254817 := by
  decide +kernel
/-- Cell 11 at j = 3684: u = 1187 + 3684*4096 = 15090851, B = 8692330258, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 8692330258 = 1 ∧ iter 87 78230972321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8692330258 ↔ P 78230972321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 9188408. -/
theorem cell11_meet : iter 40 8692330258 = iter 40 78230972321 := by
  decide +kernel
/-- Cell 12 at j = 3684: u = 7331 + 3684*8192 = 30186659, B = 17387515666, arrivals 161/150. -/
theorem cell12_arrivals :
    iter 161 17387515666 = 1 ∧ iter 150 156487640993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17387515666 ↔ P 156487640993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17387515666 ≠ iter k 156487640993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3684: u = 3235 + 3684*16384 = 60361891, B = 34768449298, arrivals 227/273. -/
theorem cell13_arrivals :
    iter 227 34768449298 = 1 ∧ iter 273 312916043681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34768449298 ↔ P 312916043681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 34768449298 = iter 272 312916043681 := by
  decide +kernel
/-- Cell 14 at j = 3684: u = 11427 + 3684*32768 = 120728739, B = 69539753746, arrivals 163/136. -/
theorem cell14_arrivals :
    iter 163 69539753746 = 1 ∧ iter 136 625857783713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69539753746 ↔ P 625857783713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69539753746 ≠ iter k 625857783713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3684: u = 27811 + 3684*131072 = 482897059, B = 278148706066, arrivals 192/165. -/
theorem cell16_arrivals :
    iter 192 278148706066 = 1 ∧ iter 165 2503338354593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278148706066 ↔ P 2503338354593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 278148706066 ≠ iter k 2503338354593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3684: u = 224419 + 3684*262144 = 965962915, B = 556394639122, arrivals 258/155. -/
theorem cell17_arrivals :
    iter 258 556394639122 = 1 ∧ iter 155 5007551752097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556394639122 ↔ P 5007551752097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 556394639122 ≠ iter k 5007551752097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3684: u = 93347 + 3684*524288 = 1931570339, B = 1112584515346, arrivals 167/167. -/
theorem cell18_arrivals :
    iter 167 1112584515346 = 1 ∧ iter 167 10013260638113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112584515346 ↔ P 10013260638113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 522702416. -/
theorem cell18_meet : iter 38 1112584515346 = iter 38 10013260638113 := by
  decide +kernel
/-- Cell 28 at j = 3684: u = 409824419 + 3684*452984832 = 1669205945507, B = 961462624612114, arrivals 283/264. -/
theorem cell28_arrivals :
    iter 283 961462624612114 = 1 ∧ iter 264 8653163621509025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961462624612114 ↔ P 8653163621509025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 961462624612114 ≠ iter k 8653163621509025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3684: [0, 1, 2, 3, 4, 5, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4244050 ≠ iter k 38196449 ∧
    iter k 8488594 ≠ iter k 76397345 ∧
    iter k 16979986 ≠ iter k 152819873 ∧
    iter k 33958162 ≠ iter k 305623457 ∧
    iter k 67914514 ≠ iter k 611230625 ∧
    iter k 135808786 ≠ iter k 1222279073 ∧
    iter k 17387515666 ≠ iter k 156487640993 ∧
    iter k 69539753746 ≠ iter k 625857783713 ∧
    iter k 278148706066 ≠ iter k 2503338354593 ∧
    iter k 556394639122 ≠ iter k 5007551752097 ∧
    iter k 961462624612114 ≠ iter k 8653163621509025 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3684
