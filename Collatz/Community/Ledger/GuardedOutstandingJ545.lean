set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 545.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 545, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 545 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 545.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ545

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










/-- Cell 0 at j = 545: u = 0 + 545*2 = 1090, B = 627922, arrivals 86/102. -/
theorem cell0_arrivals :
    iter 86 627922 = 1 ∧ iter 102 5651297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627922 ↔ P 5651297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 627922 = iter 101 5651297 := by
  decide +kernel
/-- Cell 1 at j = 545: u = 1 + 545*4 = 2181, B = 1256338, arrivals 114/76. -/
theorem cell1_arrivals :
    iter 114 1256338 = 1 ∧ iter 76 11307041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256338 ↔ P 11307041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 1256338 = iter 113 11307041 := by
  decide +kernel
/-- Cell 2 at j = 545: u = 7 + 545*8 = 4367, B = 2515474, arrivals 88/142. -/
theorem cell2_arrivals :
    iter 88 2515474 = 1 ∧ iter 142 22639265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2515474 ↔ P 22639265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 2515474 = iter 141 22639265 := by
  decide +kernel
/-- Cell 3 at j = 545: u = 11 + 545*16 = 8731, B = 5029138, arrivals 135/181. -/
theorem cell3_arrivals :
    iter 135 5029138 = 1 ∧ iter 181 45262241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5029138 ↔ P 45262241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 5029138 = iter 180 45262241 := by
  decide +kernel
/-- Cell 4 at j = 545: u = 19 + 545*32 = 17459, B = 10056466, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 10056466 = 1 ∧ iter 79 90508193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10056466 ↔ P 90508193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 955658. -/
theorem cell4_meet : iter 24 10056466 = iter 24 90508193 := by
  decide +kernel
/-- Cell 5 at j = 545: u = 3 + 545*64 = 34883, B = 20092690, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 20092690 = 1 ∧ iter 164 180834209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20092690 ↔ P 180834209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 20999. -/
theorem cell5_meet : iter 105 20092690 = iter 105 180834209 := by
  decide +kernel
/-- Cell 6 at j = 545: u = 99 + 545*128 = 69859, B = 40238866, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 40238866 = 1 ∧ iter 138 362149793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40238866 ↔ P 362149793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 574229. -/
theorem cell6_meet : iter 41 40238866 = iter 41 362149793 := by
  decide +kernel
/-- Cell 7 at j = 545: u = 35 + 545*256 = 139555, B = 80383762, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 80383762 = 1 ∧ iter 109 723453857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80383762 ↔ P 723453857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 12071180. -/
theorem cell7_meet : iter 17 80383762 = iter 17 723453857 := by
  decide +kernel
/-- Cell 8 at j = 545: u = 419 + 545*512 = 279459, B = 160968466, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 160968466 = 1 ∧ iter 86 1448716193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160968466 ↔ P 1448716193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 20395577. -/
theorem cell8_meet : iter 22 160968466 = iter 22 1448716193 := by
  decide +kernel
/-- Cell 9 at j = 545: u = 675 + 545*1024 = 558755, B = 321842962, arrivals 233/160. -/
theorem cell9_arrivals :
    iter 233 321842962 = 1 ∧ iter 160 2896586657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321842962 ↔ P 2896586657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 321842962 ≠ iter k 2896586657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 545: u = 163 + 545*2048 = 1116323, B = 643002130, arrivals 85/169. -/
theorem cell10_arrivals :
    iter 85 643002130 = 1 ∧ iter 169 5787019169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643002130 ↔ P 5787019169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 643002130 = iter 168 5787019169 := by
  decide +kernel
/-- Cell 11 at j = 545: u = 1187 + 545*4096 = 2233507, B = 1286500114, arrivals 254/170. -/
theorem cell11_arrivals :
    iter 254 1286500114 = 1 ∧ iter 170 11578501025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1286500114 ↔ P 11578501025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 253, value 2. -/
theorem cell11_meet : iter 253 1286500114 = iter 253 11578501025 := by
  decide +kernel
/-- Cell 12 at j = 545: u = 7331 + 545*8192 = 4471971, B = 2575855378, arrivals 152/125. -/
theorem cell12_arrivals :
    iter 152 2575855378 = 1 ∧ iter 125 23182698401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2575855378 ↔ P 23182698401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2575855378 ≠ iter k 23182698401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 545: u = 3235 + 545*16384 = 8932515, B = 5145128722, arrivals 199/134. -/
theorem cell13_arrivals :
    iter 199 5145128722 = 1 ∧ iter 134 46306158497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5145128722 ↔ P 46306158497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5145128722 ≠ iter k 46306158497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 545: u = 11427 + 545*32768 = 17869987, B = 10293112594, arrivals 165/173. -/
theorem cell14_arrivals :
    iter 165 10293112594 = 1 ∧ iter 173 92638013345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10293112594 ↔ P 92638013345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 10293112594 = iter 172 92638013345 := by
  decide +kernel
/-- Cell 16 at j = 545: u = 27811 + 545*131072 = 71462051, B = 41162141458, arrivals 91/137. -/
theorem cell16_arrivals :
    iter 91 41162141458 = 1 ∧ iter 137 370459273121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41162141458 ↔ P 370459273121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 41162141458 = iter 136 370459273121 := by
  decide +kernel
/-- Cell 17 at j = 545: u = 224419 + 545*262144 = 143092899, B = 82421509906, arrivals 168/122. -/
theorem cell17_arrivals :
    iter 168 82421509906 = 1 ∧ iter 122 741793589153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82421509906 ↔ P 741793589153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 82421509906 = iter 167 741793589153 := by
  decide +kernel
/-- Cell 18 at j = 545: u = 93347 + 545*524288 = 285830307, B = 164638256914, arrivals 177/242. -/
theorem cell18_arrivals :
    iter 177 164638256914 = 1 ∧ iter 242 1481744312225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164638256914 ↔ P 1481744312225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 164638256914 ≠ iter k 1481744312225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 545: u = 409824419 + 545*452984832 = 247286557859, B = 142437057326866, arrivals 266/266. -/
theorem cell28_arrivals :
    iter 266 142437057326866 = 1 ∧ iter 266 1281933515941793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142437057326866 ↔ P 1281933515941793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 349715. -/
theorem cell28_meet : iter 92 142437057326866 = iter 92 1281933515941793 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 545: [9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 321842962 ≠ iter k 2896586657 ∧
    iter k 2575855378 ≠ iter k 23182698401 ∧
    iter k 5145128722 ≠ iter k 46306158497 ∧
    iter k 164638256914 ≠ iter k 1481744312225 :=
  ⟨cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ545
