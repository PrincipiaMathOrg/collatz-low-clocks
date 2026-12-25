set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 369.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 369, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 369 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 369.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ369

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










/-- Cell 0 at j = 369: u = 0 + 369*2 = 738, B = 425170, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 425170 = 1 ∧ iter 84 3826529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425170 ↔ P 3826529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 641. -/
theorem cell0_meet : iter 49 425170 = iter 49 3826529 := by
  decide +kernel
/-- Cell 1 at j = 369: u = 1 + 369*4 = 1477, B = 850834, arrivals 58/142. -/
theorem cell1_arrivals :
    iter 58 850834 = 1 ∧ iter 142 7657505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850834 ↔ P 7657505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 850834 = iter 141 7657505 := by
  decide +kernel
/-- Cell 2 at j = 369: u = 7 + 369*8 = 2959, B = 1704466, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 1704466 = 1 ∧ iter 143 15340193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1704466 ↔ P 15340193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 136667. -/
theorem cell2_meet : iter 29 1704466 = iter 29 15340193 := by
  decide +kernel
/-- Cell 3 at j = 369: u = 11 + 369*16 = 5915, B = 3407122, arrivals 117/90. -/
theorem cell3_arrivals :
    iter 117 3407122 = 1 ∧ iter 90 30664097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3407122 ↔ P 30664097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3407122 ≠ iter k 30664097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 369: u = 19 + 369*32 = 11827, B = 6812434, arrivals 140/80. -/
theorem cell4_arrivals :
    iter 140 6812434 = 1 ∧ iter 80 61311905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6812434 ↔ P 61311905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 6812434 = iter 139 61311905 := by
  decide +kernel
/-- Cell 5 at j = 369: u = 3 + 369*64 = 23619, B = 13604626, arrivals 165/127. -/
theorem cell5_arrivals :
    iter 165 13604626 = 1 ∧ iter 127 122441633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13604626 ↔ P 122441633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 13604626 = iter 164 122441633 := by
  decide +kernel
/-- Cell 6 at j = 369: u = 99 + 369*128 = 47331, B = 27262738, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 27262738 = 1 ∧ iter 93 245364641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27262738 ↔ P 245364641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 68, value 1541. -/
theorem cell6_meet : iter 68 27262738 = iter 68 245364641 := by
  decide +kernel
/-- Cell 7 at j = 369: u = 35 + 369*256 = 94499, B = 54431506, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 54431506 = 1 ∧ iter 167 489883553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54431506 ↔ P 489883553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 8173946. -/
theorem cell7_meet : iter 17 54431506 = iter 17 489883553 := by
  decide +kernel
/-- Cell 8 at j = 369: u = 419 + 369*512 = 189347, B = 109063954, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 109063954 = 1 ∧ iter 130 981575585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109063954 ↔ P 981575585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 9212663. -/
theorem cell8_meet : iter 21 109063954 = iter 21 981575585 := by
  decide +kernel
/-- Cell 9 at j = 369: u = 675 + 369*1024 = 378531, B = 218033938, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 218033938 = 1 ∧ iter 169 1962305441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218033938 ↔ P 1962305441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 9208694. -/
theorem cell9_meet : iter 22 218033938 = iter 22 1962305441 := by
  decide +kernel
/-- Cell 10 at j = 369: u = 163 + 369*2048 = 755875, B = 435384082, arrivals 94/151. -/
theorem cell10_arrivals :
    iter 94 435384082 = 1 ∧ iter 151 3918456737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435384082 ↔ P 3918456737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 435384082 ≠ iter k 3918456737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 369: u = 1187 + 369*4096 = 1512611, B = 871264018, arrivals 133/217. -/
theorem cell11_arrivals :
    iter 133 871264018 = 1 ∧ iter 217 7841376161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871264018 ↔ P 7841376161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 871264018 = iter 216 7841376161 := by
  decide +kernel
/-- Cell 12 at j = 369: u = 7331 + 369*8192 = 3030179, B = 1745383186, arrivals 99/134. -/
theorem cell12_arrivals :
    iter 99 1745383186 = 1 ∧ iter 134 15708448673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1745383186 ↔ P 15708448673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1745383186 ≠ iter k 15708448673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 369: u = 3235 + 369*16384 = 6048931, B = 3484184338, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 3484184338 = 1 ∧ iter 127 31357659041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3484184338 ↔ P 31357659041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 933320. -/
theorem cell13_meet : iter 61 3484184338 = iter 61 31357659041 := by
  decide +kernel
/-- Cell 14 at j = 369: u = 11427 + 369*32768 = 12102819, B = 6971223826, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 6971223826 = 1 ∧ iter 239 62741014433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6971223826 ↔ P 62741014433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 7469615. -/
theorem cell14_meet : iter 59 6971223826 = iter 59 62741014433 := by
  decide +kernel
/-- Cell 16 at j = 369: u = 27811 + 369*131072 = 48393379, B = 27874586386, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 27874586386 = 1 ∧ iter 152 250871277473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27874586386 ↔ P 250871277473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 1106201. -/
theorem cell16_meet : iter 59 27874586386 = iter 59 250871277473 := by
  decide +kernel
/-- Cell 17 at j = 369: u = 224419 + 369*262144 = 96955555, B = 55846399762, arrivals 101/104. -/
theorem cell17_arrivals :
    iter 101 55846399762 = 1 ∧ iter 104 502617597857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55846399762 ↔ P 502617597857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 55846399762 ≠ iter k 502617597857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 369: u = 93347 + 369*524288 = 193555619, B = 111488036626, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 111488036626 = 1 ∧ iter 216 1003392329633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111488036626 ↔ P 1003392329633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 53092712. -/
theorem cell18_meet : iter 57 111488036626 = iter 57 1003392329633 := by
  decide +kernel
/-- Cell 28 at j = 369: u = 409824419 + 369*452984832 = 167561227427, B = 96515266998034, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 96515266998034 = 1 ∧ iter 229 868637402982305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96515266998034 ↔ P 868637402982305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 15114586025. -/
theorem cell28_meet : iter 38 96515266998034 = iter 38 868637402982305 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 369: [3, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3407122 ≠ iter k 30664097 ∧
    iter k 435384082 ≠ iter k 3918456737 ∧
    iter k 1745383186 ≠ iter k 15708448673 ∧
    iter k 55846399762 ≠ iter k 502617597857 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ369
