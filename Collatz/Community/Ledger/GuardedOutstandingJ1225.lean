set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1225.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1225, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1225 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1225.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1225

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










/-- Cell 0 at j = 1225: u = 0 + 1225*2 = 2450, B = 1411282, arrivals 100/103. -/
theorem cell0_arrivals :
    iter 100 1411282 = 1 ∧ iter 103 12701537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1411282 ↔ P 12701537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1411282 ≠ iter k 12701537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1225: u = 1 + 1225*4 = 4901, B = 2823058, arrivals 131/104. -/
theorem cell1_arrivals :
    iter 131 2823058 = 1 ∧ iter 104 25407521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2823058 ↔ P 25407521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2823058 ≠ iter k 25407521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1225: u = 7 + 1225*8 = 9807, B = 5648914, arrivals 132/124. -/
theorem cell2_arrivals :
    iter 132 5648914 = 1 ∧ iter 124 50840225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5648914 ↔ P 50840225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 5648914 = iter 131 50840225 := by
  decide +kernel
/-- Cell 3 at j = 1225: u = 11 + 1225*16 = 19611, B = 11296018, arrivals 179/76. -/
theorem cell3_arrivals :
    iter 179 11296018 = 1 ∧ iter 76 101664161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11296018 ↔ P 101664161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11296018 ≠ iter k 101664161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1225: u = 19 + 1225*32 = 39219, B = 22590226, arrivals 123/180. -/
theorem cell4_arrivals :
    iter 123 22590226 = 1 ∧ iter 180 203312033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22590226 ↔ P 203312033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22590226 ≠ iter k 203312033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1225: u = 3 + 1225*64 = 78403, B = 45160210, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 45160210 = 1 ∧ iter 108 406441889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45160210 ↔ P 406441889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 11444087. -/
theorem cell5_meet : iter 21 45160210 = iter 21 406441889 := by
  decide +kernel
/-- Cell 6 at j = 1225: u = 99 + 1225*128 = 156899, B = 90373906, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 90373906 = 1 ∧ iter 136 813365153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90373906 ↔ P 813365153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 15267818. -/
theorem cell6_meet : iter 20 90373906 = iter 20 813365153 := by
  decide +kernel
/-- Cell 7 at j = 1225: u = 35 + 1225*256 = 313635, B = 180653842, arrivals 64/64. -/
theorem cell7_arrivals :
    iter 64 180653842 = 1 ∧ iter 64 1625884577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180653842 ↔ P 1625884577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 27128675. -/
theorem cell7_meet : iter 17 180653842 = iter 17 1625884577 := by
  decide +kernel
/-- Cell 8 at j = 1225: u = 419 + 1225*512 = 627619, B = 361508626, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 361508626 = 1 ∧ iter 184 3253577633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361508626 ↔ P 3253577633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 20357822. -/
theorem cell8_meet : iter 20 361508626 = iter 20 3253577633 := by
  decide +kernel
/-- Cell 9 at j = 1225: u = 675 + 1225*1024 = 1255075, B = 722923282, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 722923282 = 1 ∧ iter 112 6506309537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722923282 ↔ P 6506309537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 20355176. -/
theorem cell9_meet : iter 21 722923282 = iter 21 6506309537 := by
  decide +kernel
/-- Cell 10 at j = 1225: u = 163 + 1225*2048 = 2508963, B = 1445162770, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 1445162770 = 1 ∧ iter 178 13006464929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1445162770 ↔ P 13006464929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 930143. -/
theorem cell10_meet : iter 74 1445162770 = iter 74 13006464929 := by
  decide +kernel
/-- Cell 11 at j = 1225: u = 1187 + 1225*4096 = 5018787, B = 2890821394, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 2890821394 = 1 ∧ iter 187 26017392545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2890821394 ↔ P 26017392545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 2790893. -/
theorem cell11_meet : iter 75 2890821394 = iter 75 26017392545 := by
  decide +kernel
/-- Cell 12 at j = 1225: u = 7331 + 1225*8192 = 10042531, B = 5784497938, arrivals 188/196. -/
theorem cell12_arrivals :
    iter 188 5784497938 = 1 ∧ iter 196 52060481441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5784497938 ↔ P 52060481441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 5784497938 = iter 195 52060481441 := by
  decide +kernel
/-- Cell 13 at j = 1225: u = 3235 + 1225*16384 = 20073635, B = 11562413842, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 11562413842 = 1 ∧ iter 132 104061724577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11562413842 ↔ P 104061724577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 48889154. -/
theorem cell13_meet : iter 38 11562413842 = iter 38 104061724577 := by
  decide +kernel
/-- Cell 14 at j = 1225: u = 11427 + 1225*32768 = 40152227, B = 23127682834, arrivals 133/198. -/
theorem cell14_arrivals :
    iter 133 23127682834 = 1 ∧ iter 198 208149145505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23127682834 ↔ P 208149145505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23127682834 ≠ iter k 208149145505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1225: u = 27811 + 1225*131072 = 160591011, B = 92500422418, arrivals 135/176. -/
theorem cell16_arrivals :
    iter 135 92500422418 = 1 ∧ iter 176 832503801761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92500422418 ↔ P 832503801761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 92500422418 ≠ iter k 832503801761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1225: u = 224419 + 1225*262144 = 321350819, B = 185098071826, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 185098071826 = 1 ∧ iter 193 1665882646433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185098071826 ↔ P 1665882646433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 20. -/
theorem cell17_meet : iter 187 185098071826 = iter 187 1665882646433 := by
  decide +kernel
/-- Cell 18 at j = 1225: u = 93347 + 1225*524288 = 642346147, B = 369991380754, arrivals 186/175. -/
theorem cell18_arrivals :
    iter 186 369991380754 = 1 ∧ iter 175 3329922426785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369991380754 ↔ P 3329922426785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 369991380754 ≠ iter k 3329922426785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1225: u = 409824419 + 1225*452984832 = 555316243619, B = 319862156324626, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 319862156324626 = 1 ∧ iter 180 2878759406921633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319862156324626 ↔ P 2878759406921633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 1608360509. -/
theorem cell28_meet : iter 81 319862156324626 = iter 81 2878759406921633 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1225: [0, 1, 3, 4, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1411282 ≠ iter k 12701537 ∧
    iter k 2823058 ≠ iter k 25407521 ∧
    iter k 11296018 ≠ iter k 101664161 ∧
    iter k 22590226 ≠ iter k 203312033 ∧
    iter k 23127682834 ≠ iter k 208149145505 ∧
    iter k 92500422418 ≠ iter k 832503801761 ∧
    iter k 369991380754 ≠ iter k 3329922426785 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1225
