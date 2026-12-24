set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 605.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 605, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 605 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 605.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ605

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










/-- Cell 0 at j = 605: u = 0 + 605*2 = 1210, B = 697042, arrivals 129/121. -/
theorem cell0_arrivals :
    iter 129 697042 = 1 ∧ iter 121 6273377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697042 ↔ P 6273377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 697042 = iter 128 6273377 := by
  decide +kernel
/-- Cell 1 at j = 605: u = 1 + 605*4 = 2421, B = 1394578, arrivals 111/203. -/
theorem cell1_arrivals :
    iter 111 1394578 = 1 ∧ iter 203 12551201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1394578 ↔ P 12551201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 202, value 2. -/
theorem cell1_meet : iter 202 1394578 = iter 202 12551201 := by
  decide +kernel
/-- Cell 2 at j = 605: u = 7 + 605*8 = 4847, B = 2791954, arrivals 169/74. -/
theorem cell2_arrivals :
    iter 169 2791954 = 1 ∧ iter 74 25127585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2791954 ↔ P 25127585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2791954 ≠ iter k 25127585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 605: u = 11 + 605*16 = 9691, B = 5582098, arrivals 94/75. -/
theorem cell3_arrivals :
    iter 94 5582098 = 1 ∧ iter 75 50238881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5582098 ↔ P 50238881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5582098 ≠ iter k 50238881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 605: u = 19 + 605*32 = 19379, B = 11162386, arrivals 76/95. -/
theorem cell4_arrivals :
    iter 76 11162386 = 1 ∧ iter 95 100461473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11162386 ↔ P 100461473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11162386 ≠ iter k 100461473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 605: u = 3 + 605*64 = 38723, B = 22304530, arrivals 96/123. -/
theorem cell5_arrivals :
    iter 96 22304530 = 1 ∧ iter 123 200740769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22304530 ↔ P 200740769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22304530 ≠ iter k 200740769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 605: u = 99 + 605*128 = 77539, B = 44662546, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 44662546 = 1 ∧ iter 97 401962913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44662546 ↔ P 401962913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 38. -/
theorem cell6_meet : iter 82 44662546 = iter 82 401962913 := by
  decide +kernel
/-- Cell 7 at j = 605: u = 35 + 605*256 = 154915, B = 89231122, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 89231122 = 1 ∧ iter 136 803080097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89231122 ↔ P 803080097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 198740. -/
theorem cell7_meet : iter 31 89231122 = iter 31 803080097 := by
  decide +kernel
/-- Cell 8 at j = 605: u = 419 + 605*512 = 310179, B = 178663186, arrivals 99/164. -/
theorem cell8_arrivals :
    iter 99 178663186 = 1 ∧ iter 164 1607968673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178663186 ↔ P 1607968673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 178663186 ≠ iter k 1607968673 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 605: u = 675 + 605*1024 = 620195, B = 357232402, arrivals 157/165. -/
theorem cell9_arrivals :
    iter 157 357232402 = 1 ∧ iter 165 3215091617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357232402 ↔ P 3215091617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 164, value 2. -/
theorem cell9_meet : iter 164 357232402 = iter 164 3215091617 := by
  decide +kernel
/-- Cell 10 at j = 605: u = 163 + 605*2048 = 1239203, B = 713781010, arrivals 128/128. -/
theorem cell10_arrivals :
    iter 128 713781010 = 1 ∧ iter 128 6424029089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 713781010 ↔ P 6424029089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 2693. -/
theorem cell10_meet : iter 83 713781010 = iter 83 6424029089 := by
  decide +kernel
/-- Cell 11 at j = 605: u = 1187 + 605*4096 = 2479267, B = 1428057874, arrivals 102/243. -/
theorem cell11_arrivals :
    iter 102 1428057874 = 1 ∧ iter 243 12852520865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1428057874 ↔ P 12852520865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1428057874 ≠ iter k 12852520865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 605: u = 7331 + 605*8192 = 4963491, B = 2858970898, arrivals 168/179. -/
theorem cell12_arrivals :
    iter 168 2858970898 = 1 ∧ iter 179 25730738081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2858970898 ↔ P 25730738081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2858970898 ≠ iter k 25730738081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 605: u = 3235 + 605*16384 = 9915555, B = 5711359762, arrivals 104/104. -/
theorem cell13_arrivals :
    iter 104 5711359762 = 1 ∧ iter 104 51402237857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5711359762 ↔ P 51402237857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 19080884. -/
theorem cell13_meet : iter 32 5711359762 = iter 32 51402237857 := by
  decide +kernel
/-- Cell 14 at j = 605: u = 11427 + 605*32768 = 19836067, B = 11425574674, arrivals 105/105. -/
theorem cell14_arrivals :
    iter 105 11425574674 = 1 ∧ iter 105 102830172065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11425574674 ↔ P 102830172065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 8598242. -/
theorem cell14_meet : iter 50 11425574674 = iter 50 102830172065 := by
  decide +kernel
/-- Cell 16 at j = 605: u = 27811 + 605*131072 = 79326371, B = 45691989778, arrivals 107/156. -/
theorem cell16_arrivals :
    iter 107 45691989778 = 1 ∧ iter 156 411227908001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45691989778 ↔ P 411227908001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 45691989778 ≠ iter k 411227908001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 605: u = 224419 + 605*262144 = 158821539, B = 91481206546, arrivals 108/108. -/
theorem cell17_arrivals :
    iter 108 91481206546 = 1 ∧ iter 108 823330858913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91481206546 ↔ P 823330858913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 533. -/
theorem cell17_meet : iter 86 91481206546 = iter 86 823330858913 := by
  decide +kernel
/-- Cell 18 at j = 605: u = 93347 + 605*524288 = 317287587, B = 182757650194, arrivals 109/158. -/
theorem cell18_arrivals :
    iter 109 182757650194 = 1 ∧ iter 158 1644818851745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182757650194 ↔ P 1644818851745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 182757650194 ≠ iter k 1644818851745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 605: u = 409824419 + 605*452984832 = 274465647779, B = 158092213120786, arrivals 190/198. -/
theorem cell28_arrivals :
    iter 190 158092213120786 = 1 ∧ iter 198 1422829918087073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158092213120786 ↔ P 1422829918087073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 197, value 2. -/
theorem cell28_meet : iter 197 158092213120786 = iter 197 1422829918087073 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 605: [2, 3, 4, 5, 8, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2791954 ≠ iter k 25127585 ∧
    iter k 5582098 ≠ iter k 50238881 ∧
    iter k 11162386 ≠ iter k 100461473 ∧
    iter k 22304530 ≠ iter k 200740769 ∧
    iter k 178663186 ≠ iter k 1607968673 ∧
    iter k 1428057874 ≠ iter k 12852520865 ∧
    iter k 2858970898 ≠ iter k 25730738081 ∧
    iter k 45691989778 ≠ iter k 411227908001 ∧
    iter k 182757650194 ≠ iter k 1644818851745 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ605
