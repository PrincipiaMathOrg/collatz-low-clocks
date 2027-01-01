set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3009.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3009, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3009 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3009.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3009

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










/-- Cell 0 at j = 3009: u = 0 + 3009*2 = 6018, B = 3466450, arrivals 144/171. -/
theorem cell0_arrivals :
    iter 144 3466450 = 1 ∧ iter 171 31198049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3466450 ↔ P 31198049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3466450 ≠ iter k 31198049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3009: u = 1 + 3009*4 = 12037, B = 6933394, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 6933394 = 1 ∧ iter 107 62400545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6933394 ↔ P 62400545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 6933394 = iter 106 62400545 := by
  decide +kernel
/-- Cell 2 at j = 3009: u = 7 + 3009*8 = 24079, B = 13869586, arrivals 127/146. -/
theorem cell2_arrivals :
    iter 127 13869586 = 1 ∧ iter 146 124826273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13869586 ↔ P 124826273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13869586 ≠ iter k 124826273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3009: u = 11 + 3009*16 = 48155, B = 27737362, arrivals 212/109. -/
theorem cell3_arrivals :
    iter 212 27737362 = 1 ∧ iter 109 249636257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27737362 ↔ P 249636257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27737362 ≠ iter k 249636257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3009: u = 19 + 3009*32 = 96307, B = 55472914, arrivals 221/124. -/
theorem cell4_arrivals :
    iter 221 55472914 = 1 ∧ iter 124 499256225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55472914 ↔ P 499256225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55472914 ≠ iter k 499256225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3009: u = 3 + 3009*64 = 192579, B = 110925586, arrivals 125/149. -/
theorem cell5_arrivals :
    iter 125 110925586 = 1 ∧ iter 149 998330273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110925586 ↔ P 998330273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 110925586 = iter 148 998330273 := by
  decide +kernel
/-- Cell 6 at j = 3009: u = 99 + 3009*128 = 385251, B = 221904658, arrivals 112/93. -/
theorem cell6_arrivals :
    iter 112 221904658 = 1 ∧ iter 93 1997141921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221904658 ↔ P 1997141921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 221904658 ≠ iter k 1997141921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3009: u = 35 + 3009*256 = 770339, B = 443715346, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 443715346 = 1 ∧ iter 94 3993438113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443715346 ↔ P 3993438113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 66632456. -/
theorem cell7_meet : iter 17 443715346 = iter 17 3993438113 := by
  decide +kernel
/-- Cell 8 at j = 3009: u = 419 + 3009*512 = 1541027, B = 887631634, arrivals 225/160. -/
theorem cell8_arrivals :
    iter 225 887631634 = 1 ∧ iter 160 7988684705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887631634 ↔ P 7988684705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 887631634 ≠ iter k 7988684705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3009: u = 675 + 3009*1024 = 3081891, B = 1775169298, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1775169298 = 1 ∧ iter 129 15976523681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1775169298 ↔ P 15976523681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 253038998. -/
theorem cell9_meet : iter 25 1775169298 = iter 25 15976523681 := by
  decide +kernel
/-- Cell 10 at j = 3009: u = 163 + 3009*2048 = 6162595, B = 3549654802, arrivals 81/154. -/
theorem cell10_arrivals :
    iter 81 3549654802 = 1 ∧ iter 154 31946893217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3549654802 ↔ P 31946893217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3549654802 ≠ iter k 31946893217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3009: u = 1187 + 3009*4096 = 12326051, B = 7099805458, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 7099805458 = 1 ∧ iter 147 63898249121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7099805458 ↔ P 63898249121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 80053292. -/
theorem cell11_meet : iter 35 7099805458 = iter 35 63898249121 := by
  decide +kernel
/-- Cell 12 at j = 3009: u = 7331 + 3009*8192 = 24657059, B = 14202466066, arrivals 137/305. -/
theorem cell12_arrivals :
    iter 137 14202466066 = 1 ∧ iter 305 127822194593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14202466066 ↔ P 127822194593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 304, value 2. -/
theorem cell12_meet : iter 304 14202466066 = iter 304 127822194593 := by
  decide +kernel
/-- Cell 13 at j = 3009: u = 3235 + 3009*16384 = 49302691, B = 28398350098, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 28398350098 = 1 ∧ iter 133 255585150881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28398350098 ↔ P 255585150881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 32493845. -/
theorem cell13_meet : iter 70 28398350098 = iter 70 255585150881 := by
  decide +kernel
/-- Cell 14 at j = 3009: u = 11427 + 3009*32768 = 98610339, B = 56799555346, arrivals 150/196. -/
theorem cell14_arrivals :
    iter 150 56799555346 = 1 ∧ iter 196 511195998113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56799555346 ↔ P 511195998113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 56799555346 = iter 195 511195998113 := by
  decide +kernel
/-- Cell 16 at j = 3009: u = 27811 + 3009*131072 = 394423459, B = 227187912466, arrivals 152/198. -/
theorem cell16_arrivals :
    iter 152 227187912466 = 1 ∧ iter 198 2044691212193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227187912466 ↔ P 2044691212193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 227187912466 = iter 197 2044691212193 := by
  decide +kernel
/-- Cell 17 at j = 3009: u = 224419 + 3009*262144 = 789015715, B = 454473051922, arrivals 161/142. -/
theorem cell17_arrivals :
    iter 161 454473051922 = 1 ∧ iter 142 4090257467297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454473051922 ↔ P 4090257467297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 454473051922 ≠ iter k 4090257467297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3009: u = 93347 + 3009*524288 = 1577675939, B = 908741340946, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 908741340946 = 1 ∧ iter 181 8178672068513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908741340946 ↔ P 8178672068513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 56988947. -/
theorem cell18_meet : iter 52 908741340946 = iter 52 8178672068513 := by
  decide +kernel
/-- Cell 28 at j = 3009: u = 409824419 + 3009*452984832 = 1363441183907, B = 785342121930514, arrivals 251/232. -/
theorem cell28_arrivals :
    iter 251 785342121930514 = 1 ∧ iter 232 7068079097374625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785342121930514 ↔ P 7068079097374625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 785342121930514 ≠ iter k 7068079097374625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3009: [0, 2, 3, 4, 6, 8, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3466450 ≠ iter k 31198049 ∧
    iter k 13869586 ≠ iter k 124826273 ∧
    iter k 27737362 ≠ iter k 249636257 ∧
    iter k 55472914 ≠ iter k 499256225 ∧
    iter k 221904658 ≠ iter k 1997141921 ∧
    iter k 887631634 ≠ iter k 7988684705 ∧
    iter k 3549654802 ≠ iter k 31946893217 ∧
    iter k 454473051922 ≠ iter k 4090257467297 ∧
    iter k 785342121930514 ≠ iter k 7068079097374625 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3009
