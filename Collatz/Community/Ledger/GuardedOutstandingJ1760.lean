set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1760.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1760, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1760 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1760.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1760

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










/-- Cell 0 at j = 1760: u = 0 + 1760*2 = 3520, B = 2027602, arrivals 59/129. -/
theorem cell0_arrivals :
    iter 59 2027602 = 1 ∧ iter 129 18248417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2027602 ↔ P 18248417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 2027602 = iter 128 18248417 := by
  decide +kernel
/-- Cell 1 at j = 1760: u = 1 + 1760*4 = 7041, B = 4055698, arrivals 122/122. -/
theorem cell1_arrivals :
    iter 122 4055698 = 1 ∧ iter 122 36501281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4055698 ↔ P 36501281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 25724. -/
theorem cell1_meet : iter 39 4055698 = iter 39 36501281 := by
  decide +kernel
/-- Cell 2 at j = 1760: u = 7 + 1760*8 = 14087, B = 8114194, arrivals 177/131. -/
theorem cell2_arrivals :
    iter 177 8114194 = 1 ∧ iter 131 73027745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8114194 ↔ P 73027745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 176, value 2. -/
theorem cell2_meet : iter 176 8114194 = iter 176 73027745 := by
  decide +kernel
/-- Cell 3 at j = 1760: u = 11 + 1760*16 = 28171, B = 16226578, arrivals 116/178. -/
theorem cell3_arrivals :
    iter 116 16226578 = 1 ∧ iter 178 146039201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16226578 ↔ P 146039201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 177, value 2. -/
theorem cell3_meet : iter 177 16226578 = iter 177 146039201 := by
  decide +kernel
/-- Cell 4 at j = 1760: u = 19 + 1760*32 = 56339, B = 32451346, arrivals 117/117. -/
theorem cell4_arrivals :
    iter 117 32451346 = 1 ∧ iter 117 292062113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32451346 ↔ P 292062113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 100, value 497. -/
theorem cell4_meet : iter 100 32451346 = iter 100 292062113 := by
  decide +kernel
/-- Cell 5 at j = 1760: u = 3 + 1760*64 = 112643, B = 64882450, arrivals 180/115. -/
theorem cell5_arrivals :
    iter 180 64882450 = 1 ∧ iter 115 583942049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64882450 ↔ P 583942049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64882450 ≠ iter k 583942049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1760: u = 99 + 1760*128 = 225379, B = 129818386, arrivals 65/165. -/
theorem cell6_arrivals :
    iter 65 129818386 = 1 ∧ iter 165 1168365473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129818386 ↔ P 1168365473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 129818386 = iter 164 1168365473 := by
  decide +kernel
/-- Cell 7 at j = 1760: u = 35 + 1760*256 = 450595, B = 259542802, arrivals 220/220. -/
theorem cell7_arrivals :
    iter 220 259542802 = 1 ∧ iter 220 2335885217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259542802 ↔ P 2335885217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25983587. -/
theorem cell7_meet : iter 16 259542802 = iter 16 2335885217 := by
  decide +kernel
/-- Cell 8 at j = 1760: u = 419 + 1760*512 = 901539, B = 519286546, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 519286546 = 1 ∧ iter 99 4673578913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519286546 ↔ P 4673578913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 38990468. -/
theorem cell8_meet : iter 18 519286546 = iter 18 4673578913 := by
  decide +kernel
/-- Cell 9 at j = 1760: u = 675 + 1760*1024 = 1802915, B = 1038479122, arrivals 168/195. -/
theorem cell9_arrivals :
    iter 168 1038479122 = 1 ∧ iter 195 9346312097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038479122 ↔ P 9346312097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1038479122 ≠ iter k 9346312097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1760: u = 163 + 1760*2048 = 3604643, B = 2076274450, arrivals 158/223. -/
theorem cell10_arrivals :
    iter 158 2076274450 = 1 ∧ iter 223 18686470049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2076274450 ↔ P 18686470049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2076274450 ≠ iter k 18686470049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1760: u = 1187 + 1760*4096 = 7210147, B = 4153044754, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4153044754 = 1 ∧ iter 159 37377402785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4153044754 ↔ P 37377402785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 463016. -/
theorem cell11_meet : iter 48 4153044754 = iter 48 37377402785 := by
  decide +kernel
/-- Cell 12 at j = 1760: u = 7331 + 1760*8192 = 14425251, B = 8308944658, arrivals 141/252. -/
theorem cell12_arrivals :
    iter 141 8308944658 = 1 ∧ iter 252 74780501921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8308944658 ↔ P 74780501921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8308944658 ≠ iter k 74780501921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1760: u = 3235 + 1760*16384 = 28839075, B = 16611307282, arrivals 153/253. -/
theorem cell13_arrivals :
    iter 153 16611307282 = 1 ∧ iter 253 149501765537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16611307282 ↔ P 149501765537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 252, value 2. -/
theorem cell13_meet : iter 252 16611307282 = iter 252 149501765537 := by
  decide +kernel
/-- Cell 14 at j = 1760: u = 11427 + 1760*32768 = 57683107, B = 33225469714, arrivals 189/200. -/
theorem cell14_arrivals :
    iter 189 33225469714 = 1 ∧ iter 200 299029227425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33225469714 ↔ P 299029227425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33225469714 ≠ iter k 299029227425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1760: u = 27811 + 1760*131072 = 230714531, B = 132891569938, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 132891569938 = 1 ∧ iter 164 1196024129441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132891569938 ↔ P 1196024129441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 79017626. -/
theorem cell16_meet : iter 44 132891569938 = iter 44 1196024129441 := by
  decide +kernel
/-- Cell 17 at j = 1760: u = 224419 + 1760*262144 = 461597859, B = 265880366866, arrivals 192/108. -/
theorem cell17_arrivals :
    iter 192 265880366866 = 1 ∧ iter 108 2392923301793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265880366866 ↔ P 2392923301793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 265880366866 = iter 191 2392923301793 := by
  decide +kernel
/-- Cell 18 at j = 1760: u = 93347 + 1760*524288 = 922840227, B = 531555970834, arrivals 112/112. -/
theorem cell18_arrivals :
    iter 112 531555970834 = 1 ∧ iter 112 4784003737505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531555970834 ↔ P 4784003737505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 266679317. -/
theorem cell18_meet : iter 49 531555970834 = iter 49 4784003737505 := by
  decide +kernel
/-- Cell 28 at j = 1760: u = 409824419 + 1760*452984832 = 797663128739, B = 459453962153746, arrivals 198/220. -/
theorem cell28_arrivals :
    iter 198 459453962153746 = 1 ∧ iter 220 4135085659383713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459453962153746 ↔ P 4135085659383713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 459453962153746 = iter 219 4135085659383713 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1760: [5, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 64882450 ≠ iter k 583942049 ∧
    iter k 1038479122 ≠ iter k 9346312097 ∧
    iter k 2076274450 ≠ iter k 18686470049 ∧
    iter k 8308944658 ≠ iter k 74780501921 ∧
    iter k 33225469714 ≠ iter k 299029227425 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1760
