set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1485.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1485, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1485 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1485.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1485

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










/-- Cell 0 at j = 1485: u = 0 + 1485*2 = 2970, B = 1710802, arrivals 143/105. -/
theorem cell0_arrivals :
    iter 143 1710802 = 1 ∧ iter 105 15397217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1710802 ↔ P 15397217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1710802 = iter 142 15397217 := by
  decide +kernel
/-- Cell 1 at j = 1485: u = 1 + 1485*4 = 5941, B = 3422098, arrivals 60/155. -/
theorem cell1_arrivals :
    iter 60 3422098 = 1 ∧ iter 155 30798881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3422098 ↔ P 30798881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3422098 ≠ iter k 30798881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1485: u = 7 + 1485*8 = 11887, B = 6846994, arrivals 145/140. -/
theorem cell2_arrivals :
    iter 145 6846994 = 1 ∧ iter 140 61622945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6846994 ↔ P 61622945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6846994 ≠ iter k 61622945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1485: u = 11 + 1485*16 = 23771, B = 13692178, arrivals 111/184. -/
theorem cell3_arrivals :
    iter 111 13692178 = 1 ∧ iter 184 123229601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13692178 ↔ P 123229601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13692178 ≠ iter k 123229601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1485: u = 19 + 1485*32 = 47539, B = 27382546, arrivals 239/112. -/
theorem cell4_arrivals :
    iter 239 27382546 = 1 ∧ iter 112 246442913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27382546 ↔ P 246442913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27382546 ≠ iter k 246442913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1485: u = 3 + 1485*64 = 95043, B = 54744850, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 54744850 = 1 ∧ iter 94 492703649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54744850 ↔ P 492703649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 439445. -/
theorem cell5_meet : iter 45 54744850 = iter 45 492703649 := by
  decide +kernel
/-- Cell 6 at j = 1485: u = 99 + 1485*128 = 190179, B = 109543186, arrivals 130/176. -/
theorem cell6_arrivals :
    iter 130 109543186 = 1 ∧ iter 176 985888673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109543186 ↔ P 985888673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 175, value 2. -/
theorem cell6_meet : iter 175 109543186 = iter 175 985888673 := by
  decide +kernel
/-- Cell 7 at j = 1485: u = 35 + 1485*256 = 380195, B = 218992402, arrivals 150/66. -/
theorem cell7_arrivals :
    iter 150 218992402 = 1 ∧ iter 66 1970931617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218992402 ↔ P 1970931617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 218992402 = iter 149 1970931617 := by
  decide +kernel
/-- Cell 8 at j = 1485: u = 419 + 1485*512 = 760739, B = 438185746, arrivals 86/97. -/
theorem cell8_arrivals :
    iter 86 438185746 = 1 ∧ iter 97 3943671713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438185746 ↔ P 3943671713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 438185746 ≠ iter k 3943671713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1485: u = 675 + 1485*1024 = 1521315, B = 876277522, arrivals 87/190. -/
theorem cell9_arrivals :
    iter 87 876277522 = 1 ∧ iter 190 7886497697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876277522 ↔ P 7886497697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 876277522 ≠ iter k 7886497697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1485: u = 163 + 1485*2048 = 3041443, B = 1751871250, arrivals 153/134. -/
theorem cell10_arrivals :
    iter 153 1751871250 = 1 ∧ iter 134 15766841249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1751871250 ↔ P 15766841249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1751871250 ≠ iter k 15766841249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1485: u = 1187 + 1485*4096 = 6083747, B = 3504238354, arrivals 192/149. -/
theorem cell11_arrivals :
    iter 192 3504238354 = 1 ∧ iter 149 31538145185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3504238354 ↔ P 31538145185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3504238354 ≠ iter k 31538145185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1485: u = 7331 + 1485*8192 = 12172451, B = 7011331858, arrivals 101/150. -/
theorem cell12_arrivals :
    iter 101 7011331858 = 1 ∧ iter 150 63101986721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7011331858 ↔ P 63101986721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7011331858 ≠ iter k 63101986721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1485: u = 3235 + 1485*16384 = 24333475, B = 14016081682, arrivals 156/240. -/
theorem cell13_arrivals :
    iter 156 14016081682 = 1 ∧ iter 240 126144735137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14016081682 ↔ P 126144735137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 239, value 2. -/
theorem cell13_meet : iter 239 14016081682 = iter 239 126144735137 := by
  decide +kernel
/-- Cell 14 at j = 1485: u = 11427 + 1485*32768 = 48671907, B = 28035018514, arrivals 187/152. -/
theorem cell14_arrivals :
    iter 187 28035018514 = 1 ∧ iter 152 252315166625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28035018514 ↔ P 252315166625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28035018514 ≠ iter k 252315166625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1485: u = 27811 + 1485*131072 = 194669731, B = 112129765138, arrivals 151/170. -/
theorem cell16_arrivals :
    iter 151 112129765138 = 1 ∧ iter 170 1009167886241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112129765138 ↔ P 1009167886241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 112129765138 ≠ iter k 1009167886241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1485: u = 224419 + 1485*262144 = 389508259, B = 224356757266, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 224356757266 = 1 ∧ iter 125 2019210815393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224356757266 ↔ P 2019210815393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 59492. -/
theorem cell17_meet : iter 90 224356757266 = iter 90 2019210815393 := by
  decide +kernel
/-- Cell 18 at j = 1485: u = 93347 + 1485*524288 = 778661027, B = 448508751634, arrivals 123/156. -/
theorem cell18_arrivals :
    iter 123 448508751634 = 1 ∧ iter 156 4036578764705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448508751634 ↔ P 4036578764705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 448508751634 ≠ iter k 4036578764705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1485: u = 409824419 + 1485*452984832 = 673092299939, B = 387701164764946, arrivals 147/193. -/
theorem cell28_arrivals :
    iter 147 387701164764946 = 1 ∧ iter 193 3489310482884513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387701164764946 ↔ P 3489310482884513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 387701164764946 = iter 192 3489310482884513 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 1485: [1, 2, 3, 4, 8, 9, 10, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3422098 ≠ iter k 30798881 ∧
    iter k 6846994 ≠ iter k 61622945 ∧
    iter k 13692178 ≠ iter k 123229601 ∧
    iter k 27382546 ≠ iter k 246442913 ∧
    iter k 438185746 ≠ iter k 3943671713 ∧
    iter k 876277522 ≠ iter k 7886497697 ∧
    iter k 1751871250 ≠ iter k 15766841249 ∧
    iter k 3504238354 ≠ iter k 31538145185 ∧
    iter k 7011331858 ≠ iter k 63101986721 ∧
    iter k 28035018514 ≠ iter k 252315166625 ∧
    iter k 112129765138 ≠ iter k 1009167886241 ∧
    iter k 448508751634 ≠ iter k 4036578764705 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1485
