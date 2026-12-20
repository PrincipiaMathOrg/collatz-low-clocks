set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1094.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1094, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1094 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1094.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1094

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










/-- Cell 0 at j = 1094: u = 0 + 1094*2 = 2188, B = 1260370, arrivals 95/41. -/
theorem cell0_arrivals :
    iter 95 1260370 = 1 ∧ iter 41 11343329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260370 ↔ P 11343329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 1260370 = iter 94 11343329 := by
  decide +kernel
/-- Cell 1 at j = 1094: u = 1 + 1094*4 = 4377, B = 2521234, arrivals 77/96. -/
theorem cell1_arrivals :
    iter 77 2521234 = 1 ∧ iter 96 22691105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2521234 ↔ P 22691105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2521234 ≠ iter k 22691105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1094: u = 7 + 1094*8 = 8759, B = 5045266, arrivals 116/135. -/
theorem cell2_arrivals :
    iter 116 5045266 = 1 ∧ iter 135 45407393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5045266 ↔ P 45407393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5045266 ≠ iter k 45407393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1094: u = 11 + 1094*16 = 17515, B = 10088722, arrivals 106/163. -/
theorem cell3_arrivals :
    iter 106 10088722 = 1 ∧ iter 163 90798497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10088722 ↔ P 90798497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10088722 ≠ iter k 90798497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1094: u = 19 + 1094*32 = 35027, B = 20175634, arrivals 164/80. -/
theorem cell4_arrivals :
    iter 164 20175634 = 1 ∧ iter 80 181580705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20175634 ↔ P 181580705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 20175634 = iter 163 181580705 := by
  decide +kernel
/-- Cell 5 at j = 1094: u = 3 + 1094*64 = 70019, B = 40331026, arrivals 184/184. -/
theorem cell5_arrivals :
    iter 184 40331026 = 1 ∧ iter 184 362979233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40331026 ↔ P 362979233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 1703387. -/
theorem cell5_meet : iter 22 40331026 = iter 22 362979233 := by
  decide +kernel
/-- Cell 6 at j = 1094: u = 99 + 1094*128 = 140131, B = 80715538, arrivals 166/109. -/
theorem cell6_arrivals :
    iter 166 80715538 = 1 ∧ iter 109 726439841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80715538 ↔ P 726439841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 80715538 ≠ iter k 726439841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1094: u = 35 + 1094*256 = 280099, B = 161337106, arrivals 121/83. -/
theorem cell7_arrivals :
    iter 121 161337106 = 1 ∧ iter 83 1452033953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161337106 ↔ P 1452033953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 161337106 = iter 120 1452033953 := by
  decide +kernel
/-- Cell 8 at j = 1094: u = 419 + 1094*512 = 560547, B = 322875154, arrivals 206/114. -/
theorem cell8_arrivals :
    iter 206 322875154 = 1 ∧ iter 114 2905876385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322875154 ↔ P 2905876385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 322875154 = iter 205 2905876385 := by
  decide +kernel
/-- Cell 9 at j = 1094: u = 675 + 1094*1024 = 1120931, B = 645656338, arrivals 112/164. -/
theorem cell9_arrivals :
    iter 112 645656338 = 1 ∧ iter 164 5810907041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645656338 ↔ P 5810907041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 645656338 = iter 163 5810907041 := by
  decide +kernel
/-- Cell 10 at j = 1094: u = 163 + 1094*2048 = 2240675, B = 1290628882, arrivals 170/116. -/
theorem cell10_arrivals :
    iter 170 1290628882 = 1 ∧ iter 116 11615659937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1290628882 ↔ P 11615659937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1290628882 = iter 169 11615659937 := by
  decide +kernel
/-- Cell 11 at j = 1094: u = 1187 + 1094*4096 = 4482211, B = 2581753618, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 2581753618 = 1 ∧ iter 106 23235782561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2581753618 ↔ P 23235782561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 60716. -/
theorem cell11_meet : iter 55 2581753618 = iter 55 23235782561 := by
  decide +kernel
/-- Cell 12 at j = 1094: u = 7331 + 1094*8192 = 8969379, B = 5166362386, arrivals 172/172. -/
theorem cell12_arrivals :
    iter 172 5166362386 = 1 ∧ iter 172 46497261473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5166362386 ↔ P 46497261473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 136685. -/
theorem cell12_meet : iter 58 5166362386 = iter 58 46497261473 := by
  decide +kernel
/-- Cell 13 at j = 1094: u = 3235 + 1094*16384 = 17927331, B = 10326142738, arrivals 116/192. -/
theorem cell13_arrivals :
    iter 116 10326142738 = 1 ∧ iter 192 92935284641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10326142738 ↔ P 92935284641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 10326142738 = iter 191 92935284641 := by
  decide +kernel
/-- Cell 14 at j = 1094: u = 11427 + 1094*32768 = 35859619, B = 20655140626, arrivals 174/169. -/
theorem cell14_arrivals :
    iter 174 20655140626 = 1 ∧ iter 169 185896265633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20655140626 ↔ P 185896265633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20655140626 ≠ iter k 185896265633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1094: u = 27811 + 1094*131072 = 143420579, B = 82610253586, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 82610253586 = 1 ∧ iter 233 743492282273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82610253586 ↔ P 743492282273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 523949249. -/
theorem cell16_meet : iter 39 82610253586 = iter 39 743492282273 := by
  decide +kernel
/-- Cell 17 at j = 1094: u = 224419 + 1094*262144 = 287009955, B = 165317734162, arrivals 234/215. -/
theorem cell17_arrivals :
    iter 234 165317734162 = 1 ∧ iter 215 1487859607457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165317734162 ↔ P 1487859607457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 165317734162 ≠ iter k 1487859607457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1094: u = 93347 + 1094*524288 = 573664419, B = 330430705426, arrivals 121/235. -/
theorem cell18_arrivals :
    iter 121 330430705426 = 1 ∧ iter 235 2973876348833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330430705426 ↔ P 2973876348833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 234, value 2. -/
theorem cell18_meet : iter 234 330430705426 = iter 234 2973876348833 := by
  decide +kernel
/-- Cell 28 at j = 1094: u = 409824419 + 1094*452984832 = 495975230627, B = 285681732841234, arrivals 178/202. -/
theorem cell28_arrivals :
    iter 178 285681732841234 = 1 ∧ iter 202 2571135595571105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285681732841234 ↔ P 2571135595571105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 201, value 2. -/
theorem cell28_meet : iter 201 285681732841234 = iter 201 2571135595571105 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1094: [1, 2, 3, 6, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2521234 ≠ iter k 22691105 ∧
    iter k 5045266 ≠ iter k 45407393 ∧
    iter k 10088722 ≠ iter k 90798497 ∧
    iter k 80715538 ≠ iter k 726439841 ∧
    iter k 20655140626 ≠ iter k 185896265633 ∧
    iter k 165317734162 ≠ iter k 1487859607457 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1094
