set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1557.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1557, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1557 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1557.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1557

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










/-- Cell 0 at j = 1557: u = 0 + 1557*2 = 3114, B = 1793746, arrivals 86/67. -/
theorem cell0_arrivals :
    iter 86 1793746 = 1 ∧ iter 67 16143713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1793746 ↔ P 16143713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1793746 ≠ iter k 16143713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1557: u = 1 + 1557*4 = 6229, B = 3587986, arrivals 152/87. -/
theorem cell1_arrivals :
    iter 152 3587986 = 1 ∧ iter 87 32291873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3587986 ↔ P 32291873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3587986 ≠ iter k 32291873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1557: u = 7 + 1557*8 = 12463, B = 7178770, arrivals 126/99. -/
theorem cell2_arrivals :
    iter 126 7178770 = 1 ∧ iter 99 64608929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7178770 ↔ P 64608929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7178770 ≠ iter k 64608929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1557: u = 11 + 1557*16 = 24923, B = 14355730, arrivals 100/89. -/
theorem cell3_arrivals :
    iter 100 14355730 = 1 ∧ iter 89 129201569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14355730 ↔ P 129201569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14355730 ≠ iter k 129201569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1557: u = 19 + 1557*32 = 49843, B = 28709650, arrivals 155/90. -/
theorem cell4_arrivals :
    iter 155 28709650 = 1 ∧ iter 90 258386849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28709650 ↔ P 258386849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28709650 ≠ iter k 258386849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1557: u = 3 + 1557*64 = 99651, B = 57399058, arrivals 167/167. -/
theorem cell5_arrivals :
    iter 167 57399058 = 1 ∧ iter 167 516591521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57399058 ↔ P 516591521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 415145. -/
theorem cell5_meet : iter 61 57399058 = iter 61 516591521 := by
  decide +kernel
/-- Cell 6 at j = 1557: u = 99 + 1557*128 = 199395, B = 114851602, arrivals 195/73. -/
theorem cell6_arrivals :
    iter 195 114851602 = 1 ∧ iter 73 1033664417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114851602 ↔ P 1033664417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 194, value 2. -/
theorem cell6_meet : iter 194 114851602 = iter 194 1033664417 := by
  decide +kernel
/-- Cell 7 at j = 1557: u = 35 + 1557*256 = 398627, B = 229609234, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 229609234 = 1 ∧ iter 158 2066483105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229609234 ↔ P 2066483105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 64, value 23066. -/
theorem cell7_meet : iter 64 229609234 = iter 64 2066483105 := by
  decide +kernel
/-- Cell 8 at j = 1557: u = 419 + 1557*512 = 797603, B = 459419410, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 459419410 = 1 ∧ iter 178 4134774689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459419410 ↔ P 4134774689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 19403642. -/
theorem cell8_meet : iter 22 459419410 = iter 22 4134774689 := by
  decide +kernel
/-- Cell 9 at j = 1557: u = 675 + 1557*1024 = 1595043, B = 918744850, arrivals 95/160. -/
theorem cell9_arrivals :
    iter 95 918744850 = 1 ∧ iter 160 8268703649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918744850 ↔ P 8268703649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 918744850 ≠ iter k 8268703649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1557: u = 163 + 1557*2048 = 3188899, B = 1836805906, arrivals 153/107. -/
theorem cell10_arrivals :
    iter 153 1836805906 = 1 ∧ iter 107 16531253153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1836805906 ↔ P 16531253153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 152, value 2. -/
theorem cell10_meet : iter 152 1836805906 = iter 152 16531253153 := by
  decide +kernel
/-- Cell 11 at j = 1557: u = 1187 + 1557*4096 = 6378659, B = 3674107666, arrivals 162/162. -/
theorem cell11_arrivals :
    iter 162 3674107666 = 1 ∧ iter 162 33066968993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3674107666 ↔ P 33066968993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 18412049. -/
theorem cell11_meet : iter 33 3674107666 = iter 33 33066968993 := by
  decide +kernel
/-- Cell 12 at j = 1557: u = 7331 + 1557*8192 = 12762275, B = 7351070482, arrivals 182/144. -/
theorem cell12_arrivals :
    iter 182 7351070482 = 1 ∧ iter 144 66159634337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7351070482 ↔ P 66159634337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7351070482 = iter 181 66159634337 := by
  decide +kernel
/-- Cell 13 at j = 1557: u = 3235 + 1557*16384 = 25513123, B = 14695558930, arrivals 80/80. -/
theorem cell13_arrivals :
    iter 80 14695558930 = 1 ∧ iter 80 132260030369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14695558930 ↔ P 132260030369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 6904109. -/
theorem cell13_meet : iter 38 14695558930 = iter 38 132260030369 := by
  decide +kernel
/-- Cell 14 at j = 1557: u = 11427 + 1557*32768 = 51031203, B = 29393973010, arrivals 287/287. -/
theorem cell14_arrivals :
    iter 287 29393973010 = 1 ∧ iter 287 264545757089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29393973010 ↔ P 264545757089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 279643556. -/
theorem cell14_meet : iter 40 29393973010 = iter 40 264545757089 := by
  decide +kernel
/-- Cell 16 at j = 1557: u = 27811 + 1557*131072 = 204106915, B = 117565583122, arrivals 186/251. -/
theorem cell16_arrivals :
    iter 186 117565583122 = 1 ∧ iter 251 1058090248097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117565583122 ↔ P 1058090248097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 117565583122 ≠ iter k 1058090248097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1557: u = 224419 + 1557*262144 = 408382627, B = 235228393234, arrivals 187/244. -/
theorem cell17_arrivals :
    iter 187 235228393234 = 1 ∧ iter 244 2117055539105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235228393234 ↔ P 2117055539105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 235228393234 ≠ iter k 2117055539105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1557: u = 93347 + 1557*524288 = 816409763, B = 470252023570, arrivals 188/337. -/
theorem cell18_arrivals :
    iter 188 470252023570 = 1 ∧ iter 337 4232268212129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470252023570 ↔ P 4232268212129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 470252023570 ≠ iter k 4232268212129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1557: u = 409824419 + 1557*452984832 = 705707207843, B = 406487351717650, arrivals 155/342. -/
theorem cell28_arrivals :
    iter 155 406487351717650 = 1 ∧ iter 342 3658386165458849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406487351717650 ↔ P 3658386165458849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 406487351717650 ≠ iter k 3658386165458849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1557: [0, 1, 2, 3, 4, 9, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1793746 ≠ iter k 16143713 ∧
    iter k 3587986 ≠ iter k 32291873 ∧
    iter k 7178770 ≠ iter k 64608929 ∧
    iter k 14355730 ≠ iter k 129201569 ∧
    iter k 28709650 ≠ iter k 258386849 ∧
    iter k 918744850 ≠ iter k 8268703649 ∧
    iter k 117565583122 ≠ iter k 1058090248097 ∧
    iter k 235228393234 ≠ iter k 2117055539105 ∧
    iter k 470252023570 ≠ iter k 4232268212129 ∧
    iter k 406487351717650 ≠ iter k 3658386165458849 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1557
