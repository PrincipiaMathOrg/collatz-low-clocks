set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1608.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1608, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1608 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1608.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1608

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










/-- Cell 0 at j = 1608: u = 0 + 1608*2 = 3216, B = 1852498, arrivals 78/235. -/
theorem cell0_arrivals :
    iter 78 1852498 = 1 ∧ iter 235 16672481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1852498 ↔ P 16672481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1852498 ≠ iter k 16672481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1608: u = 1 + 1608*4 = 6433, B = 3705490, arrivals 141/125. -/
theorem cell1_arrivals :
    iter 141 3705490 = 1 ∧ iter 125 33349409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3705490 ↔ P 33349409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3705490 = iter 140 33349409 := by
  decide +kernel
/-- Cell 2 at j = 1608: u = 7 + 1608*8 = 12871, B = 7413778, arrivals 96/134. -/
theorem cell2_arrivals :
    iter 96 7413778 = 1 ∧ iter 134 66724001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7413778 ↔ P 66724001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7413778 = iter 133 66724001 := by
  decide +kernel
/-- Cell 3 at j = 1608: u = 11 + 1608*16 = 25739, B = 14825746, arrivals 143/127. -/
theorem cell3_arrivals :
    iter 143 14825746 = 1 ∧ iter 127 133431713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14825746 ↔ P 133431713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 14825746 = iter 142 133431713 := by
  decide +kernel
/-- Cell 4 at j = 1608: u = 19 + 1608*32 = 51475, B = 29649682, arrivals 155/155. -/
theorem cell4_arrivals :
    iter 155 29649682 = 1 ∧ iter 155 266847137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29649682 ↔ P 266847137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 31772. -/
theorem cell4_meet : iter 59 29649682 = iter 59 266847137 := by
  decide +kernel
/-- Cell 5 at j = 1608: u = 3 + 1608*64 = 102915, B = 59279122, arrivals 156/99. -/
theorem cell5_arrivals :
    iter 156 59279122 = 1 ∧ iter 99 533512097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59279122 ↔ P 533512097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59279122 ≠ iter k 533512097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1608: u = 99 + 1608*128 = 205923, B = 118611730, arrivals 241/81. -/
theorem cell6_arrivals :
    iter 241 118611730 = 1 ∧ iter 81 1067505569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118611730 ↔ P 1067505569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 240, value 2. -/
theorem cell6_meet : iter 240 118611730 = iter 240 1067505569 := by
  decide +kernel
/-- Cell 7 at j = 1608: u = 35 + 1608*256 = 411683, B = 237129490, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 237129490 = 1 ∧ iter 158 2134165409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237129490 ↔ P 2134165409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23739725. -/
theorem cell7_meet : iter 16 237129490 = iter 16 2134165409 := by
  decide +kernel
/-- Cell 8 at j = 1608: u = 419 + 1608*512 = 823715, B = 474459922, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 474459922 = 1 ∧ iter 86 4270139297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474459922 ↔ P 4270139297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 35624675. -/
theorem cell8_meet : iter 18 474459922 = iter 18 4270139297 := by
  decide +kernel
/-- Cell 9 at j = 1608: u = 675 + 1608*1024 = 1647267, B = 948825874, arrivals 149/87. -/
theorem cell9_arrivals :
    iter 149 948825874 = 1 ∧ iter 87 8539432865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948825874 ↔ P 8539432865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 948825874 = iter 148 8539432865 := by
  decide +kernel
/-- Cell 10 at j = 1608: u = 163 + 1608*2048 = 3293347, B = 1896967954, arrivals 104/134. -/
theorem cell10_arrivals :
    iter 104 1896967954 = 1 ∧ iter 134 17072711585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1896967954 ↔ P 17072711585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 133, value 2. -/
theorem cell10_meet : iter 133 1896967954 = iter 133 17072711585 := by
  decide +kernel
/-- Cell 11 at j = 1608: u = 1187 + 1608*4096 = 6587555, B = 3794431762, arrivals 86/119. -/
theorem cell11_arrivals :
    iter 86 3794431762 = 1 ∧ iter 119 34149885857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3794431762 ↔ P 34149885857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3794431762 ≠ iter k 34149885857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1608: u = 7331 + 1608*8192 = 13180067, B = 7591718674, arrivals 106/120. -/
theorem cell12_arrivals :
    iter 106 7591718674 = 1 ∧ iter 120 68325468065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7591718674 ↔ P 68325468065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 2. -/
theorem cell12_meet : iter 119 7591718674 = iter 119 68325468065 := by
  decide +kernel
/-- Cell 13 at j = 1608: u = 3235 + 1608*16384 = 26348707, B = 15176855314, arrivals 153/121. -/
theorem cell13_arrivals :
    iter 153 15176855314 = 1 ∧ iter 121 136591697825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15176855314 ↔ P 136591697825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 152, value 2. -/
theorem cell13_meet : iter 152 15176855314 = iter 152 136591697825 := by
  decide +kernel
/-- Cell 14 at j = 1608: u = 11427 + 1608*32768 = 52702371, B = 30356565778, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 30356565778 = 1 ∧ iter 154 273209092001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30356565778 ↔ P 273209092001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 90148619. -/
theorem cell14_meet : iter 29 30356565778 = iter 29 273209092001 := by
  decide +kernel
/-- Cell 16 at j = 1608: u = 27811 + 1608*131072 = 210791587, B = 121415954194, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 121415954194 = 1 ∧ iter 156 1092743587745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121415954194 ↔ P 1092743587745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 3212255. -/
theorem cell16_meet : iter 58 121415954194 = iter 58 1092743587745 := by
  decide +kernel
/-- Cell 17 at j = 1608: u = 224419 + 1608*262144 = 421751971, B = 242929135378, arrivals 157/157. -/
theorem cell17_arrivals :
    iter 157 242929135378 = 1 ∧ iter 157 2186362218401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242929135378 ↔ P 2186362218401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 17138882. -/
theorem cell17_meet : iter 55 242929135378 = iter 55 2186362218401 := by
  decide +kernel
/-- Cell 18 at j = 1608: u = 93347 + 1608*524288 = 843148451, B = 485653507858, arrivals 150/242. -/
theorem cell18_arrivals :
    iter 150 485653507858 = 1 ∧ iter 242 4370881570721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485653507858 ↔ P 4370881570721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 241, value 2. -/
theorem cell18_meet : iter 241 485653507858 = iter 241 4370881570721 := by
  decide +kernel
/-- Cell 28 at j = 1608: u = 409824419 + 1608*452984832 = 728809434275, B = 419794234142482, arrivals 258/258. -/
theorem cell28_arrivals :
    iter 258 419794234142482 = 1 ∧ iter 258 3778148107282337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419794234142482 ↔ P 3778148107282337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 131482122194. -/
theorem cell28_meet : iter 37 419794234142482 = iter 37 3778148107282337 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1608: [0, 5, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1852498 ≠ iter k 16672481 ∧
    iter k 59279122 ≠ iter k 533512097 ∧
    iter k 3794431762 ≠ iter k 34149885857 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1608
