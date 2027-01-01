set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3730.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3730, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3730 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3730.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3730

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










/-- Cell 0 at j = 3730: u = 0 + 3730*2 = 7460, B = 4297042, arrivals 138/81. -/
theorem cell0_arrivals :
    iter 138 4297042 = 1 ∧ iter 81 38673377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4297042 ↔ P 38673377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4297042 ≠ iter k 38673377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3730: u = 1 + 3730*4 = 14921, B = 8594578, arrivals 101/82. -/
theorem cell1_arrivals :
    iter 101 8594578 = 1 ∧ iter 82 77351201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8594578 ↔ P 77351201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8594578 ≠ iter k 77351201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3730: u = 7 + 3730*8 = 29847, B = 17191954, arrivals 83/102. -/
theorem cell2_arrivals :
    iter 83 17191954 = 1 ∧ iter 102 154727585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17191954 ↔ P 154727585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17191954 ≠ iter k 154727585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3730: u = 11 + 3730*16 = 59691, B = 34382098, arrivals 106/160. -/
theorem cell3_arrivals :
    iter 106 34382098 = 1 ∧ iter 160 309438881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34382098 ↔ P 309438881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 34382098 = iter 159 309438881 := by
  decide +kernel
/-- Cell 4 at j = 3730: u = 19 + 3730*32 = 119379, B = 68762386, arrivals 58/226. -/
theorem cell4_arrivals :
    iter 58 68762386 = 1 ∧ iter 226 618861473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68762386 ↔ P 618861473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 225, value 2. -/
theorem cell4_meet : iter 225 68762386 = iter 225 618861473 := by
  decide +kernel
/-- Cell 5 at j = 3730: u = 3 + 3730*64 = 238723, B = 137504530, arrivals 97/208. -/
theorem cell5_arrivals :
    iter 97 137504530 = 1 ∧ iter 208 1237540769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137504530 ↔ P 1237540769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137504530 ≠ iter k 1237540769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3730: u = 99 + 3730*128 = 477539, B = 275062546, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 275062546 = 1 ∧ iter 171 2475562913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275062546 ↔ P 2475562913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 22054727. -/
theorem cell6_meet : iter 29 275062546 = iter 29 2475562913 := by
  decide +kernel
/-- Cell 7 at j = 3730: u = 35 + 3730*256 = 954915, B = 550031122, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 550031122 = 1 ∧ iter 164 4950280097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550031122 ↔ P 4950280097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 51, value 620885. -/
theorem cell7_meet : iter 51 550031122 = iter 51 4950280097 := by
  decide +kernel
/-- Cell 8 at j = 3730: u = 419 + 3730*512 = 1910179, B = 1100263186, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1100263186 = 1 ∧ iter 92 9902368673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100263186 ↔ P 9902368673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 185879063. -/
theorem cell8_meet : iter 20 1100263186 = iter 20 9902368673 := by
  decide +kernel
/-- Cell 9 at j = 3730: u = 675 + 3730*1024 = 3820195, B = 2200432402, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2200432402 = 1 ∧ iter 166 19803891617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2200432402 ↔ P 19803891617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 69701672. -/
theorem cell9_meet : iter 24 2200432402 = iter 24 19803891617 := by
  decide +kernel
/-- Cell 10 at j = 3730: u = 163 + 3730*2048 = 7639203, B = 4400181010, arrivals 148/113. -/
theorem cell10_arrivals :
    iter 148 4400181010 = 1 ∧ iter 113 39601629089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4400181010 ↔ P 39601629089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4400181010 ≠ iter k 39601629089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3730: u = 1187 + 3730*4096 = 15279267, B = 8800857874, arrivals 114/176. -/
theorem cell11_arrivals :
    iter 114 8800857874 = 1 ∧ iter 176 79207720865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8800857874 ↔ P 79207720865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 8800857874 = iter 175 79207720865 := by
  decide +kernel
/-- Cell 12 at j = 3730: u = 7331 + 3730*8192 = 30563491, B = 17604570898, arrivals 112/215. -/
theorem cell12_arrivals :
    iter 112 17604570898 = 1 ∧ iter 215 158441138081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17604570898 ↔ P 158441138081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17604570898 ≠ iter k 158441138081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3730: u = 3235 + 3730*16384 = 61115555, B = 35202559762, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 35202559762 = 1 ∧ iter 116 316823037857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35202559762 ↔ P 316823037857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 176410514. -/
theorem cell13_meet : iter 33 35202559762 = iter 33 316823037857 := by
  decide +kernel
/-- Cell 14 at j = 3730: u = 11427 + 3730*32768 = 122236067, B = 70407974674, arrivals 114/152. -/
theorem cell14_arrivals :
    iter 114 70407974674 = 1 ∧ iter 152 633671772065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70407974674 ↔ P 633671772065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 70407974674 = iter 151 633671772065 := by
  decide +kernel
/-- Cell 16 at j = 3730: u = 27811 + 3730*131072 = 488926371, B = 281621589778, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 281621589778 = 1 ∧ iter 116 2534594308001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281621589778 ↔ P 2534594308001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 206966. -/
theorem cell16_meet : iter 60 281621589778 = iter 60 2534594308001 := by
  decide +kernel
/-- Cell 17 at j = 3730: u = 224419 + 3730*262144 = 978021539, B = 563340406546, arrivals 155/117. -/
theorem cell17_arrivals :
    iter 155 563340406546 = 1 ∧ iter 117 5070063658913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563340406546 ↔ P 5070063658913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 563340406546 = iter 154 5070063658913 := by
  decide +kernel
/-- Cell 18 at j = 3730: u = 93347 + 3730*524288 = 1955687587, B = 1126476050194, arrivals 221/156. -/
theorem cell18_arrivals :
    iter 221 1126476050194 = 1 ∧ iter 156 10138284451745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126476050194 ↔ P 10138284451745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1126476050194 ≠ iter k 10138284451745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3730: u = 409824419 + 3730*452984832 = 1690043247779, B = 973464910720786, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 973464910720786 = 1 ∧ iter 245 8761184196487073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973464910720786 ↔ P 8761184196487073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 144706103768. -/
theorem cell28_meet : iter 46 973464910720786 = iter 46 8761184196487073 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3730: [0, 1, 2, 5, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4297042 ≠ iter k 38673377 ∧
    iter k 8594578 ≠ iter k 77351201 ∧
    iter k 17191954 ≠ iter k 154727585 ∧
    iter k 137504530 ≠ iter k 1237540769 ∧
    iter k 4400181010 ≠ iter k 39601629089 ∧
    iter k 17604570898 ≠ iter k 158441138081 ∧
    iter k 1126476050194 ≠ iter k 10138284451745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3730
