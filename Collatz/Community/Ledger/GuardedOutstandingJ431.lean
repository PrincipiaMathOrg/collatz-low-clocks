set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 431.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 431, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 431 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 431.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ431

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










/-- Cell 0 at j = 431: u = 0 + 431*2 = 862, B = 496594, arrivals 119/81. -/
theorem cell0_arrivals :
    iter 119 496594 = 1 ∧ iter 81 4469345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496594 ↔ P 4469345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 496594 = iter 118 4469345 := by
  decide +kernel
/-- Cell 1 at j = 431: u = 1 + 431*4 = 1725, B = 993682, arrivals 47/82. -/
theorem cell1_arrivals :
    iter 47 993682 = 1 ∧ iter 82 8943137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993682 ↔ P 8943137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 993682 ≠ iter k 8943137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 431: u = 7 + 431*8 = 3455, B = 1990162, arrivals 140/83. -/
theorem cell2_arrivals :
    iter 140 1990162 = 1 ∧ iter 83 17911457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1990162 ↔ P 17911457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1990162 ≠ iter k 17911457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 431: u = 11 + 431*16 = 6907, B = 3978514, arrivals 187/84. -/
theorem cell3_arrivals :
    iter 187 3978514 = 1 ∧ iter 84 35806625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3978514 ↔ P 35806625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3978514 ≠ iter k 35806625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 431: u = 19 + 431*32 = 13811, B = 7955218, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 7955218 = 1 ∧ iter 85 71596961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7955218 ↔ P 71596961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 38. -/
theorem cell4_meet : iter 70 7955218 = iter 70 71596961 := by
  decide +kernel
/-- Cell 5 at j = 431: u = 3 + 431*64 = 27587, B = 15890194, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 15890194 = 1 ∧ iter 86 143011745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15890194 ↔ P 143011745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 510212. -/
theorem cell5_meet : iter 43 15890194 = iter 43 143011745 := by
  decide +kernel
/-- Cell 6 at j = 431: u = 99 + 431*128 = 55267, B = 31833874, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 31833874 = 1 ∧ iter 114 286504865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31833874 ↔ P 286504865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 2153648. -/
theorem cell6_meet : iter 34 31833874 = iter 34 286504865 := by
  decide +kernel
/-- Cell 7 at j = 431: u = 35 + 431*256 = 110371, B = 63573778, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 63573778 = 1 ∧ iter 164 572164001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63573778 ↔ P 572164001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 14320253. -/
theorem cell7_meet : iter 18 63573778 = iter 18 572164001 := by
  decide +kernel
/-- Cell 8 at j = 431: u = 419 + 431*512 = 221091, B = 127348498, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 127348498 = 1 ∧ iter 89 1146136481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127348498 ↔ P 1146136481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 179489. -/
theorem cell8_meet : iter 38 127348498 = iter 38 1146136481 := by
  decide +kernel
/-- Cell 9 at j = 431: u = 675 + 431*1024 = 442019, B = 254603026, arrivals 155/201. -/
theorem cell9_arrivals :
    iter 155 254603026 = 1 ∧ iter 201 2291427233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254603026 ↔ P 2291427233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 254603026 = iter 200 2291427233 := by
  decide +kernel
/-- Cell 10 at j = 431: u = 163 + 431*2048 = 882851, B = 508522258, arrivals 129/129. -/
theorem cell10_arrivals :
    iter 129 508522258 = 1 ∧ iter 129 4576700321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508522258 ↔ P 4576700321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 54, value 215261. -/
theorem cell10_meet : iter 54 508522258 = iter 54 4576700321 := by
  decide +kernel
/-- Cell 11 at j = 431: u = 1187 + 431*4096 = 1766563, B = 1017540370, arrivals 92/176. -/
theorem cell11_arrivals :
    iter 92 1017540370 = 1 ∧ iter 176 9157863329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017540370 ↔ P 9157863329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 1017540370 = iter 175 9157863329 := by
  decide +kernel
/-- Cell 12 at j = 431: u = 7331 + 431*8192 = 3538083, B = 2037935890, arrivals 120/177. -/
theorem cell12_arrivals :
    iter 120 2037935890 = 1 ∧ iter 177 18341423009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2037935890 ↔ P 18341423009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2037935890 ≠ iter k 18341423009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 431: u = 3235 + 431*16384 = 7064739, B = 4069289746, arrivals 75/132. -/
theorem cell13_arrivals :
    iter 75 4069289746 = 1 ∧ iter 132 36623607713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4069289746 ↔ P 36623607713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4069289746 ≠ iter k 36623607713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 431: u = 11427 + 431*32768 = 14134435, B = 8141434642, arrivals 95/133. -/
theorem cell14_arrivals :
    iter 95 8141434642 = 1 ∧ iter 133 73272911777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8141434642 ↔ P 73272911777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 132, value 2. -/
theorem cell14_meet : iter 132 8141434642 = iter 132 73272911777 := by
  decide +kernel
/-- Cell 16 at j = 431: u = 27811 + 431*131072 = 56519843, B = 32555429650, arrivals 162/124. -/
theorem cell16_arrivals :
    iter 162 32555429650 = 1 ∧ iter 124 292998866849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32555429650 ↔ P 292998866849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 32555429650 = iter 161 292998866849 := by
  decide +kernel
/-- Cell 17 at j = 431: u = 224419 + 431*262144 = 113208483, B = 65208086290, arrivals 98/144. -/
theorem cell17_arrivals :
    iter 98 65208086290 = 1 ∧ iter 144 586872776609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65208086290 ↔ P 586872776609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 65208086290 = iter 143 586872776609 := by
  decide +kernel
/-- Cell 18 at j = 431: u = 93347 + 431*524288 = 226061475, B = 130211409682, arrivals 183/164. -/
theorem cell18_arrivals :
    iter 183 130211409682 = 1 ∧ iter 164 1171902687137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130211409682 ↔ P 1171902687137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 130211409682 ≠ iter k 1171902687137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 431: u = 409824419 + 431*452984832 = 195646287011, B = 112692261318418, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 112692261318418 = 1 ∧ iter 169 1014230351865761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112692261318418 ↔ P 1014230351865761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 2774. -/
theorem cell28_meet : iter 124 112692261318418 = iter 124 1014230351865761 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 431: [1, 2, 3, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 993682 ≠ iter k 8943137 ∧
    iter k 1990162 ≠ iter k 17911457 ∧
    iter k 3978514 ≠ iter k 35806625 ∧
    iter k 2037935890 ≠ iter k 18341423009 ∧
    iter k 4069289746 ≠ iter k 36623607713 ∧
    iter k 130211409682 ≠ iter k 1171902687137 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ431
