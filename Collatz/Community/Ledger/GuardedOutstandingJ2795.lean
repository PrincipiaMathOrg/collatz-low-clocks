set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2795.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2795, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2795 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2795.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2795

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










/-- Cell 0 at j = 2795: u = 0 + 2795*2 = 5590, B = 3219922, arrivals 101/82. -/
theorem cell0_arrivals :
    iter 101 3219922 = 1 ∧ iter 82 28979297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3219922 ↔ P 28979297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3219922 ≠ iter k 28979297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2795: u = 1 + 2795*4 = 11181, B = 6440338, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 6440338 = 1 ∧ iter 156 57963041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6440338 ↔ P 57963041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 64550. -/
theorem cell1_meet : iter 32 6440338 = iter 32 57963041 := by
  decide +kernel
/-- Cell 2 at j = 2795: u = 7 + 2795*8 = 22367, B = 12883474, arrivals 111/103. -/
theorem cell2_arrivals :
    iter 111 12883474 = 1 ∧ iter 103 115951265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12883474 ↔ P 115951265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 12883474 = iter 110 115951265 := by
  decide +kernel
/-- Cell 3 at j = 2795: u = 11 + 2795*16 = 44731, B = 25765138, arrivals 158/139. -/
theorem cell3_arrivals :
    iter 158 25765138 = 1 ∧ iter 139 231886241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25765138 ↔ P 231886241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25765138 ≠ iter k 231886241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2795: u = 19 + 2795*32 = 89459, B = 51528466, arrivals 159/159. -/
theorem cell4_arrivals :
    iter 159 51528466 = 1 ∧ iter 159 463756193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51528466 ↔ P 463756193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 47. -/
theorem cell4_meet : iter 93 51528466 = iter 93 463756193 := by
  decide +kernel
/-- Cell 5 at j = 2795: u = 3 + 2795*64 = 178883, B = 103036690, arrivals 141/106. -/
theorem cell5_arrivals :
    iter 141 103036690 = 1 ∧ iter 106 927330209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103036690 ↔ P 927330209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103036690 ≠ iter k 927330209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2795: u = 99 + 2795*128 = 357859, B = 206126866, arrivals 264/77. -/
theorem cell6_arrivals :
    iter 264 206126866 = 1 ∧ iter 77 1855141793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206126866 ↔ P 1855141793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 206126866 ≠ iter k 1855141793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2795: u = 35 + 2795*256 = 715555, B = 412159762, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 412159762 = 1 ∧ iter 89 3709437857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412159762 ↔ P 3709437857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 208891487. -/
theorem cell7_meet : iter 20 412159762 = iter 20 3709437857 := by
  decide +kernel
/-- Cell 8 at j = 2795: u = 419 + 2795*512 = 1431459, B = 824520466, arrivals 171/144. -/
theorem cell8_arrivals :
    iter 171 824520466 = 1 ∧ iter 144 7420684193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824520466 ↔ P 7420684193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 824520466 ≠ iter k 7420684193 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2795: u = 675 + 2795*1024 = 2862755, B = 1648946962, arrivals 164/210. -/
theorem cell9_arrivals :
    iter 164 1648946962 = 1 ∧ iter 210 14840522657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1648946962 ↔ P 14840522657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 1648946962 = iter 209 14840522657 := by
  decide +kernel
/-- Cell 10 at j = 2795: u = 163 + 2795*2048 = 5724323, B = 3297210130, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 3297210130 = 1 ∧ iter 111 29674891169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3297210130 ↔ P 29674891169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 33, value 5507768. -/
theorem cell10_meet : iter 33 3297210130 = iter 33 29674891169 := by
  decide +kernel
/-- Cell 11 at j = 2795: u = 1187 + 2795*4096 = 11449507, B = 6594916114, arrivals 112/109. -/
theorem cell11_arrivals :
    iter 112 6594916114 = 1 ∧ iter 109 59354245025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6594916114 ↔ P 59354245025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6594916114 ≠ iter k 59354245025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2795: u = 7331 + 2795*8192 = 22903971, B = 13192687378, arrivals 94/167. -/
theorem cell12_arrivals :
    iter 94 13192687378 = 1 ∧ iter 167 118734186401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13192687378 ↔ P 118734186401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13192687378 ≠ iter k 118734186401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2795: u = 3235 + 2795*16384 = 45796515, B = 26378792722, arrivals 149/160. -/
theorem cell13_arrivals :
    iter 149 26378792722 = 1 ∧ iter 160 237409134497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26378792722 ↔ P 237409134497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26378792722 ≠ iter k 237409134497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2795: u = 11427 + 2795*32768 = 91597987, B = 52760440594, arrivals 169/253. -/
theorem cell14_arrivals :
    iter 169 52760440594 = 1 ∧ iter 253 474843965345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52760440594 ↔ P 474843965345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 252, value 2. -/
theorem cell14_meet : iter 252 52760440594 = iter 252 474843965345 := by
  decide +kernel
/-- Cell 16 at j = 2795: u = 27811 + 2795*131072 = 366374051, B = 211031453458, arrivals 152/155. -/
theorem cell16_arrivals :
    iter 152 211031453458 = 1 ∧ iter 155 1899283081121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211031453458 ↔ P 1899283081121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211031453458 ≠ iter k 1899283081121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2795: u = 224419 + 2795*262144 = 732916899, B = 422160133906, arrivals 145/180. -/
theorem cell17_arrivals :
    iter 145 422160133906 = 1 ∧ iter 180 3799441205153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422160133906 ↔ P 3799441205153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 422160133906 ≠ iter k 3799441205153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2795: u = 93347 + 2795*524288 = 1465478307, B = 844115504914, arrivals 119/192. -/
theorem cell18_arrivals :
    iter 119 844115504914 = 1 ∧ iter 192 7597039544225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844115504914 ↔ P 7597039544225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 844115504914 ≠ iter k 7597039544225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2795: u = 409824419 + 2795*452984832 = 1266502429859, B = 729505399598866, arrivals 243/159. -/
theorem cell28_arrivals :
    iter 243 729505399598866 = 1 ∧ iter 159 6565548596389793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729505399598866 ↔ P 6565548596389793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 729505399598866 = iter 242 6565548596389793 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2795: [0, 3, 5, 6, 8, 11, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3219922 ≠ iter k 28979297 ∧
    iter k 25765138 ≠ iter k 231886241 ∧
    iter k 103036690 ≠ iter k 927330209 ∧
    iter k 206126866 ≠ iter k 1855141793 ∧
    iter k 824520466 ≠ iter k 7420684193 ∧
    iter k 6594916114 ≠ iter k 59354245025 ∧
    iter k 13192687378 ≠ iter k 118734186401 ∧
    iter k 26378792722 ≠ iter k 237409134497 ∧
    iter k 211031453458 ≠ iter k 1899283081121 ∧
    iter k 422160133906 ≠ iter k 3799441205153 ∧
    iter k 844115504914 ≠ iter k 7597039544225 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2795
