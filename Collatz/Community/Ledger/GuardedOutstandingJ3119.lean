set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3119.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3119, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3119 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3119.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3119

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










/-- Cell 0 at j = 3119: u = 0 + 3119*2 = 6238, B = 3593170, arrivals 125/63. -/
theorem cell0_arrivals :
    iter 125 3593170 = 1 ∧ iter 63 32338529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3593170 ↔ P 32338529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 3593170 = iter 124 32338529 := by
  decide +kernel
/-- Cell 1 at j = 3119: u = 1 + 3119*4 = 12477, B = 7186834, arrivals 134/199. -/
theorem cell1_arrivals :
    iter 134 7186834 = 1 ∧ iter 199 64681505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7186834 ↔ P 64681505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7186834 ≠ iter k 64681505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3119: u = 7 + 3119*8 = 24959, B = 14376466, arrivals 127/154. -/
theorem cell2_arrivals :
    iter 127 14376466 = 1 ∧ iter 154 129388193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14376466 ↔ P 129388193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14376466 ≠ iter k 129388193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3119: u = 11 + 3119*16 = 49915, B = 28751122, arrivals 82/82. -/
theorem cell3_arrivals :
    iter 82 28751122 = 1 ∧ iter 82 258760097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28751122 ↔ P 258760097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 24014. -/
theorem cell3_meet : iter 34 28751122 = iter 34 258760097 := by
  decide +kernel
/-- Cell 4 at j = 3119: u = 19 + 3119*32 = 99827, B = 57500434, arrivals 91/137. -/
theorem cell4_arrivals :
    iter 91 57500434 = 1 ∧ iter 137 517503905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57500434 ↔ P 517503905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 57500434 = iter 136 517503905 := by
  decide +kernel
/-- Cell 5 at j = 3119: u = 3 + 3119*64 = 199619, B = 114980626, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 114980626 = 1 ∧ iter 152 1034825633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114980626 ↔ P 1034825633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 9345017. -/
theorem cell5_meet : iter 48 114980626 = iter 48 1034825633 := by
  decide +kernel
/-- Cell 6 at j = 3119: u = 99 + 3119*128 = 399331, B = 230014738, arrivals 69/93. -/
theorem cell6_arrivals :
    iter 69 230014738 = 1 ∧ iter 93 2070132641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230014738 ↔ P 2070132641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 92, value 2. -/
theorem cell6_meet : iter 92 230014738 = iter 92 2070132641 := by
  decide +kernel
/-- Cell 7 at j = 3119: u = 35 + 3119*256 = 798499, B = 459935506, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 459935506 = 1 ∧ iter 197 4139419553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459935506 ↔ P 4139419553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 103602341. -/
theorem cell7_meet : iter 18 459935506 = iter 18 4139419553 := by
  decide +kernel
/-- Cell 8 at j = 3119: u = 419 + 3119*512 = 1597347, B = 920071954, arrivals 87/133. -/
theorem cell8_arrivals :
    iter 87 920071954 = 1 ∧ iter 133 8280647585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920071954 ↔ P 8280647585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 920071954 = iter 132 8280647585 := by
  decide +kernel
/-- Cell 9 at j = 3119: u = 675 + 3119*1024 = 3194531, B = 1840049938, arrivals 199/199. -/
theorem cell9_arrivals :
    iter 199 1840049938 = 1 ∧ iter 199 16560449441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1840049938 ↔ P 16560449441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 13129175. -/
theorem cell9_meet : iter 42 1840049938 = iter 42 16560449441 := by
  decide +kernel
/-- Cell 10 at j = 3119: u = 163 + 3119*2048 = 6387875, B = 3679416082, arrivals 157/108. -/
theorem cell10_arrivals :
    iter 157 3679416082 = 1 ∧ iter 108 33114744737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3679416082 ↔ P 33114744737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3679416082 ≠ iter k 33114744737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3119: u = 1187 + 3119*4096 = 12776611, B = 7359328018, arrivals 201/158. -/
theorem cell11_arrivals :
    iter 201 7359328018 = 1 ∧ iter 158 66233952161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7359328018 ↔ P 66233952161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7359328018 ≠ iter k 66233952161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3119: u = 7331 + 3119*8192 = 25558179, B = 14721511186, arrivals 137/145. -/
theorem cell12_arrivals :
    iter 137 14721511186 = 1 ∧ iter 145 132493600673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14721511186 ↔ P 132493600673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 14721511186 = iter 144 132493600673 := by
  decide +kernel
/-- Cell 13 at j = 3119: u = 3235 + 3119*16384 = 51104931, B = 29436440338, arrivals 165/160. -/
theorem cell13_arrivals :
    iter 165 29436440338 = 1 ∧ iter 160 264927963041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29436440338 ↔ P 264927963041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29436440338 ≠ iter k 264927963041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3119: u = 11427 + 3119*32768 = 102214819, B = 58875735826, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 58875735826 = 1 ∧ iter 204 529881622433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58875735826 ↔ P 529881622433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 43859. -/
theorem cell14_meet : iter 79 58875735826 = iter 79 529881622433 := by
  decide +kernel
/-- Cell 16 at j = 3119: u = 27811 + 3119*131072 = 408841379, B = 235492634386, arrivals 163/114. -/
theorem cell16_arrivals :
    iter 163 235492634386 = 1 ∧ iter 114 2119433709473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235492634386 ↔ P 2119433709473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 235492634386 ≠ iter k 2119433709473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3119: u = 224419 + 3119*262144 = 817851555, B = 471082495762, arrivals 142/207. -/
theorem cell17_arrivals :
    iter 142 471082495762 = 1 ∧ iter 207 4239742461857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471082495762 ↔ P 4239742461857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 471082495762 ≠ iter k 4239742461857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3119: u = 93347 + 3119*524288 = 1635347619, B = 941960228626, arrivals 227/227. -/
theorem cell18_arrivals :
    iter 227 941960228626 = 1 ∧ iter 227 8477642057633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941960228626 ↔ P 8477642057633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 472577348. -/
theorem cell18_meet : iter 49 941960228626 = iter 49 8477642057633 := by
  decide +kernel
/-- Cell 28 at j = 3119: u = 409824419 + 3119*452984832 = 1413269515427, B = 814043240886034, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 814043240886034 = 1 ∧ iter 170 7326389167974305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814043240886034 ↔ P 7326389167974305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 322687955540. -/
theorem cell28_meet : iter 43 814043240886034 = iter 43 7326389167974305 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3119: [1, 2, 10, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7186834 ≠ iter k 64681505 ∧
    iter k 14376466 ≠ iter k 129388193 ∧
    iter k 3679416082 ≠ iter k 33114744737 ∧
    iter k 7359328018 ≠ iter k 66233952161 ∧
    iter k 29436440338 ≠ iter k 264927963041 ∧
    iter k 235492634386 ≠ iter k 2119433709473 ∧
    iter k 471082495762 ≠ iter k 4239742461857 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3119
