set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2920.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2920, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2920 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2920.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2920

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










/-- Cell 0 at j = 2920: u = 0 + 2920*2 = 5840, B = 3363922, arrivals 136/136. -/
theorem cell0_arrivals :
    iter 136 3363922 = 1 ∧ iter 136 30275297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3363922 ↔ P 30275297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 182. -/
theorem cell0_meet : iter 76 3363922 = iter 76 30275297 := by
  decide +kernel
/-- Cell 1 at j = 2920: u = 1 + 2920*4 = 11681, B = 6728338, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6728338 = 1 ∧ iter 137 60555041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6728338 ↔ P 60555041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 108020. -/
theorem cell1_meet : iter 44 6728338 = iter 44 60555041 := by
  decide +kernel
/-- Cell 2 at j = 2920: u = 7 + 2920*8 = 23367, B = 13459474, arrivals 92/100. -/
theorem cell2_arrivals :
    iter 92 13459474 = 1 ∧ iter 100 121135265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13459474 ↔ P 121135265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 13459474 = iter 99 121135265 := by
  decide +kernel
/-- Cell 3 at j = 2920: u = 11 + 2920*16 = 46731, B = 26917138, arrivals 166/204. -/
theorem cell3_arrivals :
    iter 166 26917138 = 1 ∧ iter 204 242254241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26917138 ↔ P 242254241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 26917138 = iter 203 242254241 := by
  decide +kernel
/-- Cell 4 at j = 2920: u = 19 + 2920*32 = 93459, B = 53832466, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 53832466 = 1 ∧ iter 110 484492193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53832466 ↔ P 484492193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 6474494. -/
theorem cell4_meet : iter 30 53832466 = iter 30 484492193 := by
  decide +kernel
/-- Cell 5 at j = 2920: u = 3 + 2920*64 = 186883, B = 107644690, arrivals 195/141. -/
theorem cell5_arrivals :
    iter 195 107644690 = 1 ∧ iter 141 968802209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107644690 ↔ P 968802209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 107644690 = iter 194 968802209 := by
  decide +kernel
/-- Cell 6 at j = 2920: u = 99 + 2920*128 = 373859, B = 215342866, arrivals 112/180. -/
theorem cell6_arrivals :
    iter 112 215342866 = 1 ∧ iter 180 1938085793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215342866 ↔ P 1938085793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 215342866 = iter 179 1938085793 := by
  decide +kernel
/-- Cell 7 at j = 2920: u = 35 + 2920*256 = 747555, B = 430591762, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 430591762 = 1 ∧ iter 113 3875325857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430591762 ↔ P 3875325857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43107797. -/
theorem cell7_meet : iter 16 430591762 = iter 16 3875325857 := by
  decide +kernel
/-- Cell 8 at j = 2920: u = 419 + 2920*512 = 1495459, B = 861384466, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 861384466 = 1 ∧ iter 166 7752460193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861384466 ↔ P 7752460193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 64676783. -/
theorem cell8_meet : iter 18 861384466 = iter 18 7752460193 := by
  decide +kernel
/-- Cell 9 at j = 2920: u = 675 + 2920*1024 = 2990755, B = 1722674962, arrivals 145/172. -/
theorem cell9_arrivals :
    iter 145 1722674962 = 1 ∧ iter 172 15504074657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1722674962 ↔ P 15504074657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1722674962 ≠ iter k 15504074657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2920: u = 163 + 2920*2048 = 5980323, B = 3444666130, arrivals 230/211. -/
theorem cell10_arrivals :
    iter 230 3444666130 = 1 ∧ iter 211 31001995169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3444666130 ↔ P 31001995169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3444666130 ≠ iter k 31001995169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2920: u = 1187 + 2920*4096 = 11961507, B = 6889828114, arrivals 147/109. -/
theorem cell11_arrivals :
    iter 147 6889828114 = 1 ∧ iter 109 62008453025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6889828114 ↔ P 62008453025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 6889828114 = iter 146 62008453025 := by
  decide +kernel
/-- Cell 12 at j = 2920: u = 7331 + 2920*8192 = 23927971, B = 13782511378, arrivals 175/194. -/
theorem cell12_arrivals :
    iter 175 13782511378 = 1 ∧ iter 194 124042602401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13782511378 ↔ P 124042602401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13782511378 ≠ iter k 124042602401 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2920: u = 3235 + 2920*16384 = 47844515, B = 27558440722, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 27558440722 = 1 ∧ iter 168 248025966497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27558440722 ↔ P 248025966497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 4331. -/
theorem cell13_meet : iter 86 27558440722 = iter 86 248025966497 := by
  decide +kernel
/-- Cell 14 at j = 2920: u = 11427 + 2920*32768 = 95693987, B = 55119736594, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 55119736594 = 1 ∧ iter 150 496077629345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55119736594 ↔ P 496077629345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 621498197. -/
theorem cell14_meet : iter 35 55119736594 = iter 35 496077629345 := by
  decide +kernel
/-- Cell 16 at j = 2920: u = 27811 + 2920*131072 = 382758051, B = 220468637458, arrivals 152/198. -/
theorem cell16_arrivals :
    iter 152 220468637458 = 1 ∧ iter 198 1984217737121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220468637458 ↔ P 1984217737121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 220468637458 = iter 197 1984217737121 := by
  decide +kernel
/-- Cell 17 at j = 2920: u = 224419 + 2920*262144 = 765684899, B = 441034501906, arrivals 153/180. -/
theorem cell17_arrivals :
    iter 153 441034501906 = 1 ∧ iter 180 3969310517153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441034501906 ↔ P 3969310517153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 441034501906 ≠ iter k 3969310517153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2920: u = 93347 + 2920*524288 = 1531014307, B = 881864240914, arrivals 219/124. -/
theorem cell18_arrivals :
    iter 219 881864240914 = 1 ∧ iter 124 7936778168225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881864240914 ↔ P 7936778168225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 881864240914 ≠ iter k 7936778168225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2920: u = 409824419 + 2920*452984832 = 1323125533859, B = 762120307502866, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 762120307502866 = 1 ∧ iter 197 6859082767525793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762120307502866 ↔ P 6859082767525793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 537076670681. -/
theorem cell28_meet : iter 39 762120307502866 = iter 39 6859082767525793 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2920: [9, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1722674962 ≠ iter k 15504074657 ∧
    iter k 3444666130 ≠ iter k 31001995169 ∧
    iter k 13782511378 ≠ iter k 124042602401 ∧
    iter k 441034501906 ≠ iter k 3969310517153 ∧
    iter k 881864240914 ≠ iter k 7936778168225 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2920
